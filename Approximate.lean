import SmoothMin
open ConnLean
noncomputable section
namespace Hull.IntCBP

variable (p : IntCBP)
local notation "N" => p.code.length

def accuracy (n : ℕ) := smoothing n / (2 * (radial n:ℝ)^2)

lemma accuracy_pos (n : ℕ) : 0 < accuracy n := by
  have := smoothing_pos n
  unfold accuracy radial
  positivity

lemma accuracy_le (n : ℕ) : accuracy n ≤ smoothing n := by
  have r : 1 ≤ (radial n:ℝ) := by unfold radial; simp
  apply div_le_self (smoothing_pos _).le
  nlinarith

lemma small_smoothing (n : ℕ) : smoothing n ≤ 1 := by
  have r : 1 ≤ (radial n:ℝ) := by unfold radial; simp
  apply le_trans _ (tolerance_le n)
  exact div_le_self (tolerance_pos n).le (by linarith)

lemma entry_norm (i : Fin p.rows) (j : Fin p.cols) :
    ‖(p.mat i j).toComplex‖ ≤ 2 * (radial N:ℝ) := by
  have aux (x : ℤ) (hx : x.natAbs ≤ 2^N) : |(x:ℝ)| ≤ radial N := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast hx.trans (Nat.le_succ _)
  have t := Complex.norm_le_abs_re_add_abs_im (p.mat i j).toComplex
  rw [two_mul]
  exact t.trans (add_le_add (aux _ (p.mat_size i j).1) (aux _ (p.mat_size i j).2))

lemma error_close {x y : Fin p.cols → ℂ} (h : ∀ j, ‖y j - x j‖ ≤ accuracy N) (i : Fin p.rows) :
    ‖p.error y i - p.error x i‖ ≤ smoothing N := by
  have a := accuracy_pos N
  have e : p.error y i - p.error x i =
      ∑ j, (p.mat i j).toComplex * (y j - x j) := by
    simp [error,mul_sub,Finset.sum_sub_distrib]
  rw [e]
  apply (norm_sum_le _ _).trans
  have t (j) : ‖(p.mat i j).toComplex * (y j - x j)‖ ≤ 2 * (radial N:ℝ) * accuracy N := by
    rw [norm_mul]
    exact mul_le_mul (p.entry_norm i j) (h j) (norm_nonneg _) (by positivity)
  apply (Finset.sum_le_sum (fun j _ => t j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have c : (p.cols:ℝ) ≤ radial N := by exact_mod_cast p.shape.1.trans (size_le_radial N)
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  have r : 0 < (radial N:ℝ) := by unfold radial; positivity
  unfold accuracy
  exact le_of_eq (by field_simp)

lemma defect_close {x y : Fin p.cols → ℂ} (h : ∀ j, ‖y j - x j‖ ≤ accuracy N)
    (a : p.defect x ≤ tolerance N/8) : p.defect y ≤ tolerance N/2 := by
  have d := smoothing_pos N
  have t (i) : ‖p.error y i‖^2 ≤ 2*‖p.error x i‖^2 + 2*smoothing N := by
    have u := (norm_le_norm_sub_add (p.error y i) (p.error x i)).trans
      (add_le_add (p.error_close h i) le_rfl)
    apply (pow_le_pow_left₀ (norm_nonneg _) u 2).trans
    nlinarith [sq_nonneg (smoothing N - ‖p.error x i‖),small_smoothing N]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have r : (p.rows:ℝ) ≤ radial N := by exact_mod_cast p.shape.2.1.trans (size_le_radial N)
  unfold defect at a
  linarith [mul_le_mul_of_nonneg_right r d.le,smoothing_scale N]

theorem approximate {x y : Fin p.cols → ℂ} {l : Fin p.cols → ℝ}
    (h : p.smooth (smoothing N) x ≤ p.cap + p.cols*smoothing N)
    (close : ∀ j, ‖y j - x j‖ ≤ accuracy N)
    (lengths : ∀ j, |l j - ‖x j‖| ≤ smoothing N) :
    p.accept y (fun j => l j + 2*smoothing N) := by
  obtain ⟨a,b⟩ := p.smooth_bounds h
  have d := smoothing_pos N
  refine ⟨fun j => ?_,?_,p.defect_close close b⟩
  · have t := norm_le_norm_sub_add (y j) (x j)
    have u : ‖y j‖ ≤ l j + 2*smoothing N := by
      linarith [(abs_le.mp (lengths j)).1,close j,accuracy_le N]
    exact ⟨(norm_nonneg _).trans u,pow_le_pow_left₀ (norm_nonneg _) u 2⟩
  have e (j) : l j + 2*smoothing N ≤ ‖x j‖ + 3*smoothing N := by
    linarith [(abs_le.mp (lengths j)).2]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have c : (p.cols:ℝ) ≤ radial N := by exact_mod_cast p.shape.1.trans (size_le_radial N)
  unfold charge at a
  linarith [mul_le_mul_of_nonneg_right c d.le,smoothing_scale N]

end Hull.IntCBP
#print axioms Hull.IntCBP.approximate
