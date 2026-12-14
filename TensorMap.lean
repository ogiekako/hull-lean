import SpanStability
open Set
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

def U (i a : I) : ℂ := ⟨R i a,J i a⟩
def twist (b : Bool) (z : ℂ) := if b then z else conj z
def coeff : Index → I × I → ℂ := fun (i,j,s) ab => U i ab.1 * twist s (U j ab.2)
def gradient (d : Index → ℂ) (k : Index) : Space :=
  WithLp.toLp 2 (fun ab => (conj (d k) * coeff k ab).re)

lemma U_norm (i a : I) : ‖U i a‖ ≤ 4 := by
  have b : ‖U i a‖^2 ≤ 16 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    fin_cases i <;> fin_cases a <;> norm_num [U,R,J]
  nlinarith

@[simp] lemma norm_twist (s : Bool) (x : ℂ) : ‖twist s x‖ = ‖x‖ := by
  cases s <;> simp [twist]

lemma coeff_norm (k : Index) (ab : I × I) : ‖coeff k ab‖ ≤ 16 := by
  obtain ⟨i,j,s⟩ := k
  rw [coeff,norm_mul,norm_twist]
  exact (mul_le_mul (U_norm _ _) (U_norm _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma coeff_real (k : Index) (ab : I × I) : (coeff k ab).re = vector k ab := by
  obtain ⟨i,j,s⟩ := k
  cases s <;> simp [coeff,U,vector,sign,twist,Complex.mul_re]

lemma real_error {x d : ℂ} {m δ : ℝ} (hx : ‖x‖ ≤ m) (hd : ‖1-d‖ ≤ δ) :
    |x.re - (conj d * x).re| ≤ m*δ := by
  rw [← Complex.sub_re,show x - conj d * x = conj (1-d) * x by rw [map_sub,map_one,sub_mul,one_mul]]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul hx hd (norm_nonneg _) ((norm_nonneg _).trans hx)

lemma gradient_close (d : Index → ℂ) (k : Index) {δ : ℝ} (h : ‖1-d k‖ ≤ δ) :
    ‖vector k-gradient d k‖ ≤ 64*δ := by
  have pos := (norm_nonneg _).trans h
  have bound (ab : I × I) : ‖(vector k-gradient d k) ab‖ ≤ 16*δ := by
    change ‖vector k ab - (conj (d k) * coeff k ab).re‖ ≤ _
    rw [← coeff_real,Real.norm_eq_abs]
    exact real_error (coeff_norm _ _) h
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_trans (b := ∑ _ : I × I, (16*δ)^2)
  · exact Finset.sum_le_sum fun ab _ => pow_le_pow_left₀ (norm_nonneg _) (bound ab) _
  simp [I]; nlinarith

theorem gradient_span (d : Index → ℂ) (h : ∀ k, ‖1-d k‖ ≤ 6 * (2:ℝ)⁻¹ ^ 40) :
    Metric.closedBall (0:Space) ((2:ℝ)⁻¹ ^ 20) ⊆ convexHull ℝ (range (gradient d)) := by
  apply stable_ball
  intro k
  rw [mul_assoc]
  exact gradient_close d k (h k)

def row (i : I) (X : I → ℝ) := ∑ a, U i a * X a

def form (X Y : I → ℝ) (T : I × I → ℝ) : Index → ℂ :=
  fun (i,j,s) => 1 + row i X + twist s (row j Y) + ∑ ab, coeff (i,j,s) ab * T ab

lemma form_product (X Y : I → ℝ) (i j : I) (s : Bool) :
    form X Y (fun ab => X ab.1 * Y ab.2) (i,j,s) =
      (1+row i X) * twist s (1+row j Y) := by
  have a : twist s (1+row j Y) = 1 + twist s (row j Y) := by cases s <;> simp [twist]
  have b : twist s (row j Y) = ∑ y, twist s (U j y) * (Y y : ℂ) := by
    cases s <;> simp [twist,row]
  rw [form,a,b,Fintype.sum_prod_type]
  have t : (∑ x, ∑ y, coeff (i,j,s) (x,y) * ((X x * Y y : ℝ) : ℂ)) =
      row i X * ∑ y, twist s (U j y) * (Y y : ℂ) := by
    rw [row,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [coeff,Complex.ofReal_mul]; ring
  rw [t]; ring

end Hull.Tensor
#print axioms Hull.Tensor.form_product
#print axioms Hull.Tensor.gradient_span
