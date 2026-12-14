import AuxSpan
open Set
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

lemma circle_mul (a b c d : ℝ) :
    circle a b * circle c d = circle (a*c-b*d) (a*d+b*c) := by
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,circle,
    show (a*c-b*d)^2+(a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2) by ring] <;>
    simp only [div_mul_div_comm,← sub_div,← add_div] <;> congr 1 <;> ring

lemma circle_conj (a b : ℝ) : conj (circle a b) = circle a (-b) := by
  apply Complex.ext <;> simp [circle,neg_div]

lemma circle_ratio {a b r : ℝ} (h : a ≠ 0) (e : b = a*r) : circle a b = z r := by
  subst b
  have g := z_den r
  have p : 0 < a^2+(a*r)^2 := by positivity
  apply Complex.ext <;> simp only [circle,z] <;> field_simp

def plus (a b : ℝ) := (a+b)/(1-a*b)

lemma z_plus {a b : ℝ} (h : 0 < 1-a*b) : z a * z b = z (plus a b) := by
  unfold z
  rw [circle_mul,one_mul,one_mul,mul_one]
  exact circle_ratio h.ne' (by unfold plus; rw [mul_div_cancel₀ _ h.ne',add_comm])

lemma z_neg (a : ℝ) : conj (z a) = z (-a) := circle_conj _ _

lemma small_of_bound {a : ℝ} (h : |a| ≤ tiny/2) : Small a := by
  refine ⟨by unfold tiny at h; linarith,?_⟩
  have d : ‖1-z a‖^2 ≤ 4*a^2 := by
    rw [z,circle_dist (z_den a),div_le_iff₀ (z_den a)]
    nlinarith [sq_nonneg (a^2)]
  have i := pow_le_pow_left₀ (abs_nonneg a) h 2
  rw [sq_abs] at i
  apply le_of_sq_le_sq _ (by positivity)
  exact d.trans ((mul_le_mul_of_nonneg_left i (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

/-- In half-angle coordinates the second difference has a factor a*b. -/
def D (a b : ℝ) := 200 - 200*(a+b) + 178*(a^2+b^2) + 78*a*b +
  11*(a+b)*(a*b) + 78*(a*b)^2

def N (a b : ℝ) := 200 + 22*(a+b) - 200*a*b

def mix (a b : ℝ) := (4/5*a*b*N a b)/D a b

lemma aux_plus {a b : ℝ} (h : 0 < 1-a*b) :
    aux (plus a b) = circle (10*(1-a*b)-5*(a+b)) (8*(a+b)) := by
  have p : 0 < (10*(1-a*b)-5*(a+b))^2+(8*(a+b))^2 := by
    have := aux_den (plus a b)
    unfold plus at this
    field_simp at this
    nlinarith
  have q := aux_den (plus a b)
  unfold plus at q ⊢
  apply Complex.ext <;> simp only [aux,circle] <;> field_simp

set_option maxHeartbeats 1000000 in
theorem mix_value {a b : ℝ} (h : 0 < 1-a*b) (hd : 0 < D a b) :
    aux (plus a b) * conj (aux a * aux b) = z (mix a b) := by
  rw [aux_plus h,aux,aux,circle_mul,circle_conj,circle_mul]
  generalize hx : (10*(1-a*b)-5*(a+b))*_ - _ = x
  have eq : x = 5 * D a b := by rw [← hx]; unfold D; ring
  apply circle_ratio (by rw [eq]; positivity)
  rw [eq,mix]
  field_simp
  unfold N
  ring

end Hull.Tensor
#print axioms Hull.Tensor.mix_value
