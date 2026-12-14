import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic

/-!
# Plane geometry in the sup norm for the locking lemma

Points are `Fin 2 → ℝ` with the sup norm, so closed balls are axis-parallel squares.
-/

namespace Hull.Cham

open MeasureTheory Set

/-- The plane with the sup norm. -/
abbrev P := Fin 2 → ℝ

/-- The points within sup distance `ρ` of `K`. -/
def Thick (K : Set P) (ρ : ℝ) : Set P := {y | ∃ k ∈ K, ‖y - k‖ ≤ ρ}

theorem subset_thick {K : Set P} {ρ : ℝ} (hρ : 0 ≤ ρ) : K ⊆ Thick K ρ :=
  fun k hk => ⟨k, hk, by simpa using hρ⟩

/-- **Cancellation**: if a square of radius `ρ` around `x` lies within `ρ` of a closed convex
set, then `x` lies in the set. -/
theorem mem_of_thick {K : Set P} (hK : IsClosed K) (hc : Convex ℝ K) {x : P} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ∀ b : P, ‖b‖ ≤ ρ → x + b ∈ Thick K ρ) : x ∈ K := by
  by_contra hx
  obtain ⟨f, u, hfK, hfx⟩ := geometric_hahn_banach_closed_point hc hK hx
  have hcpt : IsCompact (Metric.closedBall (0 : P) ρ) := isCompact_closedBall _ _
  obtain ⟨b₀, hb₀, hmax⟩ := hcpt.exists_isMaxOn ⟨0, by simpa using hρ⟩ f.continuous.continuousOn
  rw [Metric.mem_closedBall, dist_zero_right] at hb₀
  obtain ⟨k, hk, hkb⟩ := h b₀ hb₀
  have h1 : f (x + b₀ - k) ≤ f b₀ :=
    hmax (by rw [Metric.mem_closedBall, dist_zero_right]; exact hkb)
  have h2 := hfK k hk
  rw [map_sub, map_add] at h1
  linarith

/-- Thickening a convex set containing a square is inside a homothetic copy. -/
theorem thick_subset_homothety {K : Set P} (hc : Convex ℝ K) {x₀ : P} {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 ≤ ρ) (hball : Metric.closedBall x₀ r ⊆ K) :
    Thick K ρ ⊆ AffineMap.homothety x₀ (1 + ρ / r) '' K := by
  rintro y ⟨k, hk, hky⟩
  set c := 1 + ρ / r
  have hc1 : 1 ≤ c := by have := div_nonneg hρ hr.le; linarith
  have hc0 : 0 < c := by linarith
  refine ⟨x₀ + c⁻¹ • (y - x₀), ?_, ?_⟩
  · -- `x₀ + (y - x₀) / c = c⁻¹ • k + (1 - c⁻¹) • (x₀ + (r / ρ) • (y - k))`
    rcases hρ.lt_or_eq with hρp | hρ0
    · have hm : x₀ + (r / ρ) • (y - k) ∈ K := hball (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hr hρp)]
        calc r / ρ * ‖y - k‖ ≤ r / ρ * ρ := by gcongr
          _ = r := div_mul_cancel₀ _ hρp.ne')
      have hw : 0 ≤ c⁻¹ := inv_nonneg.2 hc0.le
      have hw' : 0 ≤ 1 - c⁻¹ := by
        have := inv_le_one_of_one_le₀ hc1; linarith
      have := hc hk hm hw hw' (by ring)
      convert this using 1
      have hcr : (1 - c⁻¹) * (r / ρ) = c⁻¹ := by
        simp only [c]; field_simp; ring
      rw [smul_add, smul_smul, hcr, smul_sub, smul_sub, sub_smul, one_smul]
      abel_nf
    · subst hρ0
      have hck : c = 1 := by simp [c]
      have : y = k := by
        have := norm_nonneg (y - k)
        exact sub_eq_zero.1 (norm_le_zero_iff.1 hky)
      rw [hck, inv_one, one_smul, this, add_sub_cancel]
      exact hk
  · rw [AffineMap.homothety_apply]
    simp only [vadd_eq_add, vsub_eq_sub, add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ hc0.ne', one_smul]
    abel

theorem finrank_P : Module.finrank ℝ P = 2 := Module.finrank_fin_fun ℝ

/-- The area of a thickening of a convex set with a square of radius `r` inside. -/
theorem volume_thick_le {K : Set P} (hc : Convex ℝ K) {x₀ : P} {r ρ : ℝ} (hr : 0 < r)
    (hρ : 0 ≤ ρ) (hball : Metric.closedBall x₀ r ⊆ K) :
    volume (Thick K ρ) ≤ ENNReal.ofReal ((1 + ρ / r) ^ 2) * volume K := by
  refine (measure_mono (thick_subset_homothety hc hr hρ hball)).trans ?_
  rw [Measure.addHaar_image_homothety, finrank_P, abs_of_nonneg (by positivity)]

/-- A homothetic copy with a center in a convex set and a ratio in `[0, 1]` stays inside. -/
theorem homothety_subset {H : Set P} (hc : Convex ℝ H) {p : P} (hp : p ∈ H) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : AffineMap.homothety p s '' H ⊆ H := by
  rintro _ ⟨w, hw, rfl⟩
  rw [AffineMap.homothety_apply]
  simpa [vadd_eq_add, vsub_eq_sub, add_comm] using hc.add_smul_sub_mem hp hw ⟨hs0, hs1⟩

theorem volume_homothety (p : P) (s : ℝ) (H : Set P) :
    volume (AffineMap.homothety p s '' H) = ENNReal.ofReal (s ^ 2) * volume H := by
  rw [Measure.addHaar_image_homothety, finrank_P, abs_of_nonneg (sq_nonneg s)]

/-- A convex set containing the four corners of a parallelogram has at least its area. -/
theorem volume_ge_parallelogram {H : Set P} (hc : Convex ℝ H) (a u v : P) (h1 : a ∈ H)
    (h2 : a + u ∈ H) (h3 : a + v ∈ H) (h4 : a + u + v ∈ H) :
    ENNReal.ofReal |u 0 * v 1 - u 1 * v 0| ≤ volume H := by
  let L : P →ₗ[ℝ] P := Matrix.toLin' (Matrix.of fun i j => if j = 0 then u i else v i)
  have hL : ∀ w : P, L w = w 0 • u + w 1 • v := by
    intro w; ext i
    simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hdet : LinearMap.det L = u 0 * v 1 - u 1 * v 0 := by
    simp [L, LinearMap.det_toLin', Matrix.det_fin_two]
    ring
  have hsub : (fun y => a + y) '' (L '' Icc 0 1) ⊆ H := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw0 : w 0 ∈ Icc (0 : ℝ) 1 := ⟨hw.1 0, hw.2 0⟩
    have hw1 : w 1 ∈ Icc (0 : ℝ) 1 := ⟨hw.1 1, hw.2 1⟩
    have p1 := hc.add_smul_sub_mem h1 h2 hw0
    have p2 := hc.add_smul_sub_mem h3 h4 hw0
    have := hc.add_smul_sub_mem p1 p2 hw1
    convert this using 1
    rw [hL]
    module
  have hvol : volume ((fun y => a + y) '' (L '' Icc 0 1)) =
      ENNReal.ofReal |u 0 * v 1 - u 1 * v 0| := by
    have e : (fun y => a + y) '' (L '' Icc 0 1) = (fun y => -a + y) ⁻¹' (L '' Icc 0 1) := by
      ext z; simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨-a + z, hz, by abel⟩
    rw [e, measure_preimage_add, Measure.addHaar_image_linearMap, hdet, Real.volume_Icc_pi]
    simp
  rw [← hvol]
  exact measure_mono hsub

/-- **A closed set closed under midpoints is convex.** -/
theorem convex_of_midpoint {U : Set P} (hU : IsClosed U)
    (h : ∀ a ∈ U, ∀ b ∈ U, (1 / 2 : ℝ) • (a + b) ∈ U) : Convex ℝ U := by
  intro a ha b hb α β hα hβ hαβ
  let g : ℝ → P := fun l => (1 - l) • a + l • b
  have hg : Continuous g := by fun_prop
  have hdy : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → g (k / 2 ^ n) ∈ U := by
    intro n
    induction n with
    | zero =>
      intro k hk
      interval_cases k
      · simpa [g] using ha
      · simpa [g] using hb
    | succ n ih =>
      intro k hk
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have := ih j (by rw [pow_succ] at hk; omega)
        convert this using 2
        push_cast; rw [pow_succ]; field_simp
      · have h1 := ih j (by rw [pow_succ] at hk; omega)
        have h2 := ih (j + 1) (by rw [pow_succ] at hk; omega)
        have := h _ h1 _ h2
        convert this using 1
        simp only [g]
        push_cast
        rw [pow_succ]
        have : (2 : ℝ) ^ n ≠ 0 := by positivity
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
  -- approximate `β` by dyadic rationals from below
  have hβ1 : β ≤ 1 := by linarith
  have hlim : Filter.Tendsto (fun n : ℕ => (⌊β * 2 ^ n⌋₊ : ℝ) / 2 ^ n) Filter.atTop (nhds β) := by
    have hup : ∀ n : ℕ, (⌊β * 2 ^ n⌋₊ : ℝ) / 2 ^ n ≤ β := fun n => by
      rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have hlow : ∀ n : ℕ, β - (1 / 2) ^ n ≤ (⌊β * 2 ^ n⌋₊ : ℝ) / 2 ^ n := fun n => by
      rw [le_div_iff₀ (by positivity), sub_mul, one_div_pow, one_div_mul_cancel (by positivity)]
      have := Nat.lt_floor_add_one (β * 2 ^ n)
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub β
    simpa using this
  have hmem : ∀ n : ℕ, g ((⌊β * 2 ^ n⌋₊ : ℝ) / 2 ^ n) ∈ U := fun n =>
    hdy n _ (by
      have h1 : ⌊β * 2 ^ n⌋₊ ≤ ⌊(2 : ℝ) ^ n⌋₊ :=
        Nat.floor_le_floor (by nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n])
      have h2 : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by
        rw [show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      omega)
  have := hU.mem_of_tendsto ((hg.tendsto β).comp hlim) (Filter.Eventually.of_forall hmem)
  have hα' : α = 1 - β := by linarith
  simpa [g, hα'] using this

end Hull.Cham
