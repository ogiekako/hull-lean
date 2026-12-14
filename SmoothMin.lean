import Smooth
open ConnLean Metric
noncomputable section
namespace Hull.IntCBP

variable (p : IntCBP) {δ : ℝ}

lemma smooth_continuous (δ : ℝ) : Continuous (p.smooth δ) := by
  unfold smooth rho defect error
  fun_prop

lemma norm_le_smooth (hd : 0 < δ) (z : Fin p.cols → ℂ) : ‖z‖ ≤ p.smooth δ z := by
  apply le_trans _ (p.charge_le hd z)
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ p.charge z by unfold charge; positivity)).mpr
  intro i
  exact Finset.single_le_sum (f:=fun j => ‖z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma smooth_min (hd : 0 < δ) : ∃ z, ∀ y, p.smooth δ z ≤ p.smooth δ y := by
  let R := p.smooth δ 0
  have mem : 0 ∈ closedBall (0 : Fin p.cols → ℂ) R :=
    mem_closedBall_self ((norm_nonneg _).trans (p.norm_le_smooth hd _))
  obtain ⟨z,_,h⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,mem⟩
    (p.smooth_continuous δ).continuousOn
  refine ⟨z,fun y => ?_⟩
  by_cases t : ‖y‖ ≤ R
  · exact h (mem_closedBall.mpr (by simpa using t))
  exact (h mem).trans ((le_of_not_ge t).trans (p.norm_le_smooth hd y))

local notation "N" => p.code.length
def smoothing (n : ℕ) := tolerance n / (8 * radial n)

lemma smoothing_pos (n : ℕ) : 0 < smoothing n := by
  have := tolerance_pos n
  unfold smoothing radial
  positivity

lemma smoothing_scale (n : ℕ) : (radial n:ℝ) * smoothing n = tolerance n / 8 := by
  have h : 0 < (radial n:ℝ) := by unfold radial; positivity
  unfold smoothing
  field_simp

lemma size_le_radial (n : ℕ) : n ≤ radial n := Nat.lt_two_pow_self.le.trans (Nat.le_succ _)

lemma smooth_bounds {z : Fin p.cols → ℂ}
    (h : p.smooth (smoothing N) z ≤ p.cap + p.cols*smoothing N) :
    p.charge z ≤ p.cap + tolerance N / 8 ∧ p.defect z ≤ tolerance N / 8 := by
  have hd := smoothing_pos N
  have u : p.cols * smoothing N ≤ tolerance N / 8 := by
    rw [← smoothing_scale]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast p.shape.1.trans (size_le_radial N)) hd.le
  have b : p.smooth (smoothing N) z ≤ radial N := by
    have a : (p.cap:ℝ)+1 ≤ radial N := by exact_mod_cast p.radius_le
    linarith [tolerance_le N]
  refine ⟨(p.charge_le hd z).trans (h.trans (add_le_add le_rfl u)),?_⟩
  rw [← smoothing_scale,← div_le_iff₀ hd]
  apply le_trans _ b
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))

theorem smooth_iff : p.yes ↔ ∃ z, p.smooth (smoothing N) z ≤ p.cap + p.cols*smoothing N := by
  refine ⟨fun h => p.smooth_small h (smoothing_pos _),?_⟩
  rintro ⟨z,h⟩
  obtain ⟨a,b⟩ := p.smooth_bounds h
  unfold charge at a
  exact p.accept_sound (z:=z) (l:=fun i => ‖z i‖)
    ⟨fun _ => ⟨norm_nonneg _,le_rfl⟩,by linarith [tolerance_pos N],by linarith [tolerance_pos N]⟩

end Hull.IntCBP
#print axioms Hull.IntCBP.smooth_min
#print axioms Hull.IntCBP.smooth_iff
