import RationalCircle
import MotionCompact
open ConnLean Schoenflies Schoenflies.Plane Set
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

def pick : Fin 3 → I := ![0,1,3]

def center (i : Fin 3) := Plane.mk (R (pick i) 2) (R (pick i) 3)

def tilt (t : ℝ) (i : Fin 3) :=
  let f := fun a => (conj (G t (pick i)) * U (pick i) a).re
  Plane.mk (f 2) (f 3)

lemma center_eq : center = ![Plane.mk 1 0,Plane.mk (-11/349) (100/349),Plane.mk (-11/29) (-100/29)] := by
  funext i; fin_cases i <;> rfl

lemma center_ball : Metric.closedBall (0:Plane) (1/1000) ⊆ convexHull ℝ (range center) := by
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have bd (i : Fin 2) : |x i| ≤ 1/1000 := by
    simpa using (x.norm_apply_le i).trans hx
  let s := 1-x 0-360/100*x 1
  let w : Fin 3 → ℝ := ![22/400*s+x 0+11/100*x 1,349/400*s+349/100*x 1,29/400*s]
  apply mem_convexHull_of_exists_fintype w center
  · intro i
    fin_cases i <;> norm_num [w,s] <;> linarith [abs_le.mp (bd 0),abs_le.mp (bd 1)]
  · norm_num [Fin.sum_univ_succ,w,s]; ring
  · exact mem_range_self
  · apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,w,s,center_eq] <;> ring

theorem aux_span {t : ℝ} (h : Small t) :
    Metric.closedBall (0:Plane) ((2:ℝ)⁻¹ ^ 20) ⊆ convexHull ℝ (range (tilt t)) := by
  apply Calibration.stable (ε := 2*(4*(3*tiny))) center_ball (by positivity) (by norm_num [tiny])
  intro i
  apply Cuts.plane_bound
  · exact real_error (U_norm (pick i) 2) (G_close h _)
  · exact real_error (U_norm (pick i) 3) (G_close h _)

end Hull.Tensor
#print axioms Hull.Tensor.aux_span
