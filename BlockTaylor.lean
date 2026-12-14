import Perpendicular
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E}

def slope (v h : E) := ⟪v,h⟫ / ‖v‖
def bend (v a h : E) := ⟪perp v a,perp v h⟫ / ‖v‖
def size (v a : E) := ‖perp v a‖ / Real.sqrt ‖v‖

lemma size_nonneg (v a : E) : 0 ≤ size v a := by unfold size; positivity

lemma size_mul (v a h : E) : size v a * size v h = ‖perp v a‖ * ‖perp v h‖ / ‖v‖ := by
  rw [size,size,div_mul_div_comm,Real.mul_self_sqrt (norm_nonneg _)]

lemma size_sq (v a : E) : size v a ^ 2 = bend v a a := by
  rw [pow_two,size_mul,bend,real_inner_self_eq_norm_sq,pow_two]

lemma bend_bound (v a h : E) : |bend v a h| ≤ size v a * size v h := by
  rw [size_mul,bend,abs_div,abs_norm]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)

lemma slope_bound (hv : 0 < ‖v‖) (h : E) : |slope v h| ≤ ‖h‖ := by
  rw [slope,abs_div,abs_norm,div_le_iff₀ hv,mul_comm]
  exact abs_real_inner_le_norm _ _

lemma slope_change (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (h : E) :
    slope v h - slope w h - bend v (v-w) h =
      ((‖v‖ - ‖w‖)/‖w‖) * bend v (v-w) h +
      (1 - ⟪v,w⟫ / (‖v‖*‖w‖)) * slope v h := by
  unfold slope bend
  rw [perp_pair hv,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Block Taylor estimate at v, using relative displacement and relative test size. -/
theorem taylor (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (h : E)
    {r H : ℝ} (r1 : r ≤ 1) (er : ‖v-w‖ ≤ r * ‖w‖) (test : ‖h‖ ≤ H * ‖w‖) :
    |slope v h - slope w h - bend v (v-w) h| ≤
      r * (size v (v-w) * size v h) + 2*H*size v (v-w)^2 := by
  have d : ‖v-w‖ ≤ ‖w‖ := er.trans (mul_le_of_le_one_left hw.le r1)
  have a : 0 ≤ ⟪v,w⟫ := by
    have t := pow_le_pow_left₀ (norm_nonneg _) d 2
    rw [norm_sub_sq_real] at t
    nlinarith
  have c : ‖v‖ ≤ 2*‖w‖ := by linarith [norm_le_norm_sub_add v w]
  have t := angle hv hw a
  rw [slope_change hv hw]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_div,abs_norm,abs_of_nonneg t.1]
  refine add_le_add (mul_le_mul ((div_le_iff₀ hw).mpr ((abs_norm_sub_norm_le v w).trans er))
    (bend_bound ..) (abs_nonneg _) (by nlinarith [norm_nonneg (v-w)])) ?_
  apply (mul_le_mul t.2 ((slope_bound hv _).trans test) (abs_nonneg _) (by positivity)).trans
  rw [pow_two (size _ _),size_mul]
  have hh : 0 ≤ H := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans test) hw
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ H * ‖perp v (v-w)‖^2 by positivity)]

end Hull.Newton
#print axioms Hull.Newton.taylor
