import BlockTaylor
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E}

lemma sqrt_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : a ≤ 2*b) :
    Real.sqrt a ≤ 2*Real.sqrt b := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt ha.le,mul_pow,Real.sq_sqrt hb.le]; linarith

lemma size_compare (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (h : E) {H : ℝ}
    (a : ‖v‖ ≤ 2*‖w‖) (b : ‖w‖ ≤ 2*‖v‖) (t : ‖h‖ ≤ H * ‖v‖) :
    size v h ≤ 2 * (size w h + H * size w (v-w)) ∧
    size w h ≤ 2 * size v h + H * size w (v-w) := by
  have u : ‖h‖ / ‖v‖ ≤ H := (div_le_iff₀ hv).mpr t
  have hh : 0 ≤ H := (div_nonneg (norm_nonneg _) hv.le).trans u
  have s (x z : E) (hx : 0 < ‖x‖) : size x z * Real.sqrt ‖x‖ = ‖perp x z‖ :=
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx).ne'
  have l : ‖h‖ / ‖w‖ * ‖perp v (v-w)‖ ≤ H * ‖perp w (v-w)‖ := by
    have e : ‖h‖ / ‖w‖ * ‖perp v (v-w)‖ = ‖h‖ / ‖v‖ * ‖perp w (v-w)‖ := by
      field_simp
      linear_combination ‖h‖ * exchange hv hw
    rw [e]
    exact mul_le_mul_of_nonneg_right u (norm_nonneg _)
  constructor
  · apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hv)).mp
    rw [s _ _ hv]
    apply (perp_compare hv hw h).trans
    apply (add_le_add le_rfl l).trans
    conv => lhs; rw [← s _ h hw,← s _ (v-w) hw,← mul_assoc,← add_mul]
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_ratio hw hv b)
      (add_nonneg (size_nonneg ..) (mul_nonneg hh (size_nonneg ..)))
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hw)).mp
  rw [s _ _ hw,add_mul,mul_assoc H,s _ _ hw]
  apply (perp_compare hw hv h).trans
  rw [← neg_sub v w,map_neg,norm_neg]
  apply add_le_add _ (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  rw [← s v h hv,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_ratio hv hw a) (size_nonneg ..)

end Hull.Newton
#print axioms Hull.Newton.size_compare
