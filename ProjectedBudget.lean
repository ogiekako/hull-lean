import Width
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open ConnLean Schoenflies Set MeasureTheory Real
noncomputable section
namespace Hull

def direction (t : ℝ) := Plane.mk (cos t) (sin t)
def view (t : ℝ) := -normalForm (direction t)

lemma view_eq (t : ℝ) (x : Plane) : view t x = sin t * x 0 - cos t * x 1 := by
  change -Plane.det (direction t) x = _
  simp [direction,Plane.det]

lemma direction_ne (t : ℝ) : direction t ≠ 0 := by
  intro h
  have a := congrArg (fun x : Plane => x 0) h
  have b := congrArg (fun x : Plane => x 1) h
  simp [direction] at a b
  simpa [a,b] using sin_sq_add_cos_sq t

lemma view_integral (x : Plane) : (∫ t in 0..π, |view t x|) = 2 * ‖x‖ := by
  let z : ℂ := ⟨x 0,x 1⟩
  have eq : ‖z‖ = ‖x‖ := by
    have e : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two,z,Real.norm_eq_abs,sq]
    nlinarith [norm_nonneg z,norm_nonneg x]
  have dot (t : ℝ) : |view t x| = ‖z‖ * |sin (t-z.arg)| := by
    rw [← abs_of_nonneg (norm_nonneg z),← abs_mul,Real.sin_sub,view_eq]
    congr 1
    linear_combination sin t * (Complex.norm_mul_cos_arg z).symm -
      cos t * (Complex.norm_mul_sin_arg z).symm
  have per : Function.Periodic (fun t => |sin t|) π := fun t => by simp
  simp_rw [dot]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t => |sin t|),
    show π-z.arg = 0-z.arg+π by ring,per.intervalIntegral_add_eq _ 0,zero_add]
  have val : (∫ t in 0..π, |sin t|) = 2 := by
    have h : (∫ t in 0..π, |sin t|) = ∫ t in 0..π, sin t :=
      intervalIntegral.integral_congr fun t ht => abs_of_nonneg (sin_nonneg_of_mem_Icc
        (by rwa [uIcc_of_le pi_pos.le] at ht))
    rw [h,integral_sin,cos_zero,cos_pi]; norm_num
  rw [val,eq,mul_comm]

variable {ι : Type} [Fintype ι]

lemma view_sum (w : ι → Plane) :
    (∫ t in 0..π, ∑ i, |view t (w i)|) = 2 * ∑ i, ‖w i‖ := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun t => |view t (w i)|) volume 0 π := by
    apply Continuous.intervalIntegrable
    simp_rw [view_eq]; fun_prop
  rw [intervalIntegral.integral_finsetSum hi,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => view_integral _

lemma compare_vectors {κ : Type} [Fintype κ] {w : ι → Plane} {p : κ → Plane}
    (h : ∀ t : ℝ, (∑ i, |view t (w i)|) ≤ ∑ j, |view t (p j)|) :
    (∑ i, ‖w i‖) ≤ ∑ j, ‖p j‖ := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← view_sum,← view_sum]
  apply intervalIntegral.integral_mono_on pi_pos.le
  · apply Continuous.intervalIntegrable; simp_rw [view_eq]; fun_prop
  · apply Continuous.intervalIntegrable; simp_rw [view_eq]; fun_prop
  exact fun t _ => h t

theorem projected_budget {V : Set Plane} (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (w : ι → Plane)
    (h : ∀ l : Plane →L[ℝ] ℝ, ∃ a ∈ convexHull ℝ V, ∃ b ∈ convexHull ℝ V,
      ∑ i, |l (w i)| ≤ 2 * (l a - l b)) :
    ENNReal.ofReal (∑ i, ‖w i‖) ≤ Cost.perimeter.measure (convexHull ℝ V) := by
  obtain ⟨inst,p,eq,bd⟩ := perimeter_vectors hv hn
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  apply compare_vectors
  intro t
  obtain ⟨a,ha,b,hb,le⟩ := h (view t)
  exact le.trans (bd _ (direction t) (direction_ne t)
    (by simp [view_eq,direction,mul_comm]) _ ha _ hb)

end Hull
#print axioms Hull.projected_budget
