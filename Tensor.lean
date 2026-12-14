import Calibrate
open Set Matrix
noncomputable section
namespace Hull.Tensor

abbrev I := Fin 4
abbrev M := Matrix I I ℝ
abbrev Space := EuclideanSpace ℝ (I × I)
abbrev Index := I × I × Bool

def R : M := !![0,0,1,0; 61/349,-80/349,-11/349,100/349;
    1,0,0,0; 61/29,80/29,-11/29,-100/29]
def J : M := !![0,0,0,1; 80/349,61/349,100/349,11/349;
    0,1,0,0; -80/29,61/29,100/29,-11/29]
def K : M := !![-11/80,349/160,0,-29/160; 0,0,1,0;
    0,349/200,-61/100,29/200; 1,0,0,0]
def p : I → ℝ := ![22,349,22,29]
def q : I → ℝ := ![-198/10,3141/10,0,-261/10]

lemma inverse : K * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [K,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

lemma column (i : I) : ∑ j, |K j i| ≤ 4 := by
  fin_cases i <;> norm_num [K,Fin.sum_univ_succ]

lemma cancel (a : I) : ∑ i, p i * R i a = ∑ i, q i * J i a := by
  fin_cases a <;> norm_num [Fin.sum_univ_succ,p,q,R,J]

def sign (s : Bool) : ℝ := if s then 1 else -1

def weight : Index → ℝ := fun (i,j,s) =>
  (p i*p j + sign s*q i*q j)/(2*422^2)

def vector : Index → Space := fun (i,j,s) =>
  WithLp.toLp 2 (fun ab => R i ab.1 * R j ab.2 - sign s * J i ab.1 * J j ab.2)

lemma positive (x : Index) : 1/4000 ≤ weight x := by
  obtain ⟨i,j,s⟩ := x
  fin_cases i <;> fin_cases j <;> cases s <;> norm_num [weight,sign,p,q]

lemma total : ∑ x, weight x = 1 := by
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_bool,weight,sign,p,q]

lemma dependence (a b : I) : ∑ x, weight x * vector x (a,b) = 0 := by
  rw [Fintype.sum_prod_type]
  have h (i j : I) : (∑ s, weight (i,j,s) * vector (i,j,s) (a,b)) =
      ((p i*R i a)*(p j*R j b)-(q i*J i a)*(q j*J j b))/422^2 := by
    simp [weight,vector,sign]; ring
  simp_rw [Fintype.sum_prod_type,h,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,cancel]
  ring

def target (u : Space) : M := Matrix.of fun i j => u (i,j)
def correction (u : Space) : M := Kᵀ * target u * K

lemma reconstruct (u : Space) : Jᵀ * correction u * J = target u := by
  rw [correction,← Matrix.mul_assoc Jᵀ,← Matrix.mul_assoc Jᵀ,← transpose_mul,inverse,
    transpose_one,one_mul,Matrix.mul_assoc,inverse,mul_one]

lemma entry_bound (u : Space) (i j : I) : |correction u i j| ≤ 16 * ‖u‖ := by
  have first (b : I) : |(Kᵀ * target u) i b| ≤ 4 * ‖u‖ := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right (column i) (norm_nonneg u))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul,Matrix.transpose_apply]
    exact mul_le_mul_of_nonneg_left (by simpa [target] using u.norm_apply_le (a,b)) (abs_nonneg _)
  rw [correction,Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (column j) (show 0 ≤ 4*‖u‖ by positivity)
  rw [Finset.mul_sum] at h
  refine le_trans (b := ∑ b, 4 * ‖u‖ * |K b j|) ?_ (by linarith)
  exact Finset.sum_le_sum fun b _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (first b) (abs_nonneg _)

def delta (u : Space) : Index → ℝ := fun (i,j,s) => -sign s * correction u i j / 2

lemma delta_zero (u : Space) : ∑ x, delta u x = 0 := by
  simp [Fintype.sum_prod_type,delta,sign,neg_div]

lemma delta_image (u : Space) (a b : I) :
    ∑ x, delta u x * vector x (a,b) = u (a,b) := by
  have pair (i j : I) : ∑ s, delta u (i,j,s) * vector (i,j,s) (a,b) =
      J i a * correction u i j * J j b := by
    simp [delta,vector,sign]; ring
  simp_rw [Fintype.sum_prod_type,pair]
  have e := congrArg (fun m : M => m a b) (reconstruct u)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul] at e
  rw [Finset.sum_comm]
  exact e

/-- Explicit barycentric coefficients. Transferring mass between signs recovers
    the requested tensor while preserving total mass. -/
theorem ball : Metric.closedBall (0 : Space) (1/32000) ⊆ convexHull ℝ (range vector) := by
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  apply mem_convexHull_of_exists_fintype (fun x => weight x + delta u x) vector
  · rintro ⟨i,j,s⟩
    have bd : |correction u i j| ≤ 1/2000 := by linarith [entry_bound u i j]
    have pos := positive (i,j,s)
    cases s <;> simp only [delta,sign,ite_true,Bool.false_eq_true,ite_false] <;>
      linarith [abs_le.mp bd]
  · rw [Finset.sum_add_distrib,total,delta_zero,add_zero]
  · exact mem_range_self
  · apply PiLp.ext
    rintro ⟨a,b⟩
    change (EuclideanSpace.proj (a,b) : Space →L[ℝ] ℝ)
      (∑ i, (weight i + delta u i) • vector i) = u (a,b)
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,add_mul,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (dependence a b) (delta_image u a b)).trans (zero_add _)

end Hull.Tensor
#print axioms Hull.Tensor.ball
