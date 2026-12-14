import TensorMap
open Set
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

def circle (a b : ℝ) : ℂ := ⟨(a^2-b^2)/(a^2+b^2),2*a*b/(a^2+b^2)⟩

lemma circle_unit {a b : ℝ} (h : 0 < a^2+b^2) : ‖circle a b‖ = 1 := by
  have e : ‖circle a b‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [circle]
    field_simp; ring
  nlinarith [norm_nonneg (circle a b)]

lemma circle_dist {a b : ℝ} (h : 0 < a^2+b^2) :
    ‖1-circle a b‖^2 = 4*b^2/(a^2+b^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [circle,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  field_simp; ring

def z (t : ℝ) := circle 1 t
def aux (t : ℝ) := circle (10-5*t) (8*t)
def X (t : ℝ) : I → ℝ := ![(z t).re-1,(z t).im,(aux t).re-1,(aux t).im]
def G (t : ℝ) (i : I) := 1 + row i (X t)

lemma z_den (t : ℝ) : 0 < (1:ℝ)^2+t^2 := by positivity
lemma aux_den (t : ℝ) : 0 < (10-5*t)^2+(8*t)^2 := by nlinarith [sq_nonneg (t-1)]

lemma z_unit (t : ℝ) : ‖z t‖ = 1 := circle_unit (z_den t)
lemma aux_unit (t : ℝ) : ‖aux t‖ = 1 := circle_unit (aux_den t)

lemma row_re (i : I) (x : I → ℝ) : (row i x).re = ∑ a, R i a * x a := by
  simp [row, Complex.re_sum, Complex.mul_re, U]

lemma row_im (i : I) (x : I → ℝ) : (row i x).im = ∑ a, J i a * x a := by
  simp [row, Complex.im_sum, Complex.mul_im, U]

set_option maxHeartbeats 1500000 in
lemma G_values (t : ℝ) (i : I) :
    G t i = ![aux t,z t * conj (aux t),z t,z t * aux t] i := by
  have a := z_den t
  have b := aux_den t
  norm_num at a
  fin_cases i <;> apply Complex.ext <;>
    simp only [G,Complex.add_re,Complex.add_im,row_re,row_im] <;>
    norm_num [Fin.sum_univ_succ,X,R,J,z,aux,circle,Complex.mul_re,Complex.mul_im] <;>
    field_simp (disch := first | positivity | nlinarith) <;> ring

lemma G_unit (t : ℝ) (i : I) : ‖G t i‖ = 1 := by
  rw [G_values]
  fin_cases i <;> simp [z_unit,aux_unit]

lemma aux_close {t : ℝ} (h : |t| ≤ 1/4) : ‖1-aux t‖ ≤ 2*‖1-z t‖ := by
  have a := z_den t
  have b := aux_den t
  have sq : ‖1-aux t‖^2 ≤ 4*‖1-z t‖^2 := by
    rw [aux,z,circle_dist b,circle_dist a]
    have bd : 64 * (1^2+t^2) ≤ (10-5*t)^2+(8*t)^2 := by nlinarith [abs_le.mp h]
    rw [← mul_div_assoc,div_le_div_iff₀ b a]
    nlinarith [mul_le_mul_of_nonneg_left bd (sq_nonneg t)]
  nlinarith [norm_nonneg (1-z t)]

lemma product_close {x : ℂ} (y : ℂ) (hx : ‖x‖ = 1) :
    ‖1-x*y‖ ≤ ‖1-x‖+‖1-y‖ := by
  have h := norm_add_le (1-x) (x*(1-y))
  rwa [norm_mul,hx,one_mul,show 1-x+x*(1-y) = 1-x*y by ring] at h

lemma twist_dist (s : Bool) (x : ℂ) : ‖1-twist s x‖ = ‖1-x‖ := by
  cases s
  · change ‖1-conj x‖ = _
    simpa using Complex.norm_conj (1-x)
  rfl

abbrev tiny : ℝ := (2:ℝ)⁻¹ ^ 40
def Small (t : ℝ) := |t| ≤ 1/4 ∧ ‖1-z t‖ ≤ tiny

lemma G_close {t : ℝ} (h : Small t) (i : I) : ‖1-G t i‖ ≤ 3*tiny := by
  have a := aux_close h.1
  have b := product_close (aux t) (z_unit t)
  have c := product_close (conj (aux t)) (z_unit t)
  rw [show ‖1-conj (aux t)‖ = ‖1-aux t‖ from twist_dist false _] at c
  rw [G_values]
  have w := h.2
  fin_cases i <;> norm_num [tiny] at w ⊢ <;> linarith [norm_nonneg (1-z t)]

def directions (t u : ℝ) : Index → ℂ := fun (i,j,s) => G t i * twist s (G u j)

theorem product {t u : ℝ} (ht : Small t) (hu : Small u) :
    let T := fun ab : I × I => X t ab.1 * X u ab.2
    let d := form (X t) (X u) T
    (∀ k, ‖d k‖ = 1) ∧ d (2,2,true) = z t * z u ∧
    Metric.closedBall (0:Space) ((2:ℝ)⁻¹ ^ 20) ⊆ convexHull ℝ (range (gradient d)) := by
  have eq : form (X t) (X u) (fun ab => X t ab.1 * X u ab.2) = directions t u := by
    funext ⟨i,j,s⟩
    exact form_product _ _ i j s
  dsimp only
  rw [eq]
  refine ⟨?_,?_,gradient_span _ ?_⟩
  · rintro ⟨i,j,s⟩; simp [directions,G_unit]
  · change G t 2 * G u 2 = _
    rw [G_values,G_values]; rfl
  · rintro ⟨i,j,s⟩
    have a := product_close (twist s (G u j)) (G_unit t i)
    rw [twist_dist] at a
    change ‖1-G t i * twist s (G u j)‖ ≤ 6*tiny
    linarith [G_close ht i,G_close hu j]

end Hull.Tensor
#print axioms Hull.Tensor.product
