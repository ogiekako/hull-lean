import Hull
import Budget

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Calibration

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma weights {S : Set ι} {v : ι → E} {x : E} (h : x ∈ convexHull ℝ (v '' S)) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ S, a i = 0) ∧
      ∑ i, a i = 1 ∧ ∑ i, a i • v i = x := by
  classical
  apply mem_convexHull_iff.mp h
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨fun j => if i = j then 1 else 0,fun j => by by_cases e : i = j <;> simp [e],
      fun j hj => if_neg (by rintro rfl; contradiction),by simp,by simp [ite_smul]⟩
  · rintro _ ⟨a,ha,sa,ta,rfl⟩ _ ⟨b,hb,sb,tb,rfl⟩ s t hs ht st
    refine ⟨fun i => s*a i + t*b i,fun i => add_nonneg (mul_nonneg hs (ha i))
      (mul_nonneg ht (hb i)),fun i hi => by simp [sa i hi,sb i hi],?_,?_⟩
    · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ta,tb,mul_one,mul_one,st]
    · simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

lemma cancel {S : Set ι} {v : ι → E} {η : ℝ} (hp : 0 < η)
    (h : Metric.closedBall (0:E) η ⊆ convexHull ℝ (v '' S)) (x : E) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ S, a i = 0) ∧
      ∑ i, a i = ‖x‖/η ∧ ∑ i, a i • v i = -x := by
  by_cases he : x = 0
  · exact ⟨fun _ => 0,fun _ => le_rfl,fun _ _ => rfl,by simp [he],by simp [he]⟩
  have hn := norm_pos_iff.mpr he
  have inc : (η/‖x‖) • (-x) ∈ Metric.closedBall (0:E) η := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),norm_neg,div_mul_cancel₀ _ hn.ne']
  obtain ⟨a,ha,sa,ta,eq⟩ := weights (h inc)
  refine ⟨fun i => ‖x‖/η * a i,fun i => mul_nonneg (by positivity) (ha i),
    fun i hi => by simp [sa i hi],by rw [← Finset.mul_sum,ta,mul_one],?_⟩
  simp only [mul_smul,← Finset.smul_sum,eq]
  rw [← mul_smul,show ‖x‖/η*(η/‖x‖) = 1 by field_simp,one_smul]

lemma alignment {u z : ι → ℂ} {C : ℝ} (unit : ∀ i, ‖u i‖ = 1)
    (eq : ∑ i, ⟪u i,z i⟫ = C) (le : charge z ≤ C) :
    charge z = C ∧ ∀ i, z i = ‖z i‖ • u i := by
  have h (i : ι) (_ : i ∈ Finset.univ) : ⟪u i,z i⟫ ≤ ‖z i‖ := by
    simpa [unit i] using (le_abs_self _).trans (abs_real_inner_le_norm (u i) (z i))
  have e := (Finset.sum_le_sum h).antisymm (le.trans_eq eq.symm)
  refine ⟨e.symm.trans eq,fun i => ?_⟩
  have v := (Finset.sum_eq_sum_iff_of_le h).mp e i (Finset.mem_univ _)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have k := norm_sub_sq_real (z i) (‖z i‖ • u i)
  rw [norm_smul,Real.norm_eq_abs,abs_norm,unit i,real_inner_smul_right,real_inner_comm,v] at k
  nlinarith

end Hull.Calibration
#print axioms Hull.Calibration.alignment
#print axioms Hull.Calibration.cancel
