import Curvature
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton.Model

variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

lemma sum_sq (x h : Vec ι) : ∑ i, m.q x h i ^ 2 ≤ ‖m.J x h‖^2 := by
  rw [norm_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma cross (x a h : Vec ι) :
    ∑ i, m.q x a i * m.q x h i ≤ ‖m.J x a‖ * ‖m.J x h‖ := by
  have t : 0 ≤ ∑ i, m.q x a i * m.q x h i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (size_nonneg ..) (size_nonneg ..)
  apply (sq_le_sq₀ t (by positivity)).mp
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul (m.sum_sq _ _) (m.sum_sq _ _) (by positivity) (by positivity))

lemma remainder {x y : Vec ι} (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8) (h : Vec ι) :
    |m.grad x h - m.grad y h - ⟪m.J x (x-y),m.J x h⟫| ≤
      4*‖x-y‖ * (‖m.J x (x-y)‖ * ‖m.J x h‖) + 8*‖h‖ * ‖m.J x (x-y)‖^2 := by
  have e (i) : m.v x i - m.v y i = m.B i (x-y) := by simp [v]
  have t (i) :
      |slope (m.v x i) (m.B i h) - slope (m.v y i) (m.B i h) -
        bend (m.v x i) (m.B i (x-y)) (m.B i h)| ≤
      4*‖x-y‖ * (m.q x (x-y) i * m.q x h i) + 8*‖h‖ * m.q x (x-y) i ^ 2 := by
    have l : 4*‖x-y‖ ≤ 1 := by linarith [norm_sub_le x y]
    have a := taylor (m.near hx i).1 (m.near hy i).1 (m.B i h) l
      (by rw [e]; exact m.relative hy i _) (m.relative hy i h)
    rw [e,← mul_assoc 2,show (2:ℝ)*4 = 8 by norm_num] at a
    exact a
  have b := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at b
  apply le_trans _ (b.trans (add_le_add
    (mul_le_mul_of_nonneg_left (m.cross x (x-y) h) (by positivity))
    (mul_le_mul_of_nonneg_left (m.sum_sq x (x-y)) (by positivity))))
  rw [grad,grad,m.factor,map_sub,inner_sub_left]
  simp only [Finset.sum_sub_distrib,v]
  exact le_of_eq (by congr 1; ring)

lemma grad_zero (h : Vec ι) : m.grad 0 h = 0 := by simp [grad,v]

lemma grad_bound {y : Vec ι} (hy : ‖y‖ ≤ 1/8) (h : Vec ι) :
    |m.grad y h| ≤ 2*‖m.A y‖*‖m.A h‖ + 8*‖h‖*‖m.A y‖^2 := by
  have u := m.remainder (x:=0) (by norm_num) hy h
  rw [grad_zero,zero_sub,zero_sub,map_neg,inner_neg_left,norm_neg,norm_neg,neg_sub_neg,
    abs_sub_comm] at u
  have e := (abs_sub_abs_le_abs_sub (m.grad y h) ⟪m.A y,m.A h⟫)
  apply le_trans (by linarith only [e] :
    |m.grad y h| ≤ |m.grad y h - ⟪m.A y,m.A h⟫| + |⟪m.A y,m.A h⟫|)
  apply (add_le_add u (abs_real_inner_le_norm _ _)).trans
  unfold A
  nlinarith [mul_le_mul_of_nonneg_right hy (show 0 ≤ ‖m.J 0 y‖ * ‖m.J 0 h‖ by positivity),
    show 0 ≤ ‖m.J 0 y‖ * ‖m.J 0 h‖ by positivity]

end Hull.Newton.Model
#print axioms Hull.Newton.Model.grad_bound
