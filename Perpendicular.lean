import PivotStep
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v w : E}

def perp (v : E) : E →ₗ[ℝ] E := LinearMap.id - (proj v).smulRight v

lemma perp_eq (v h : E) : perp v h = h - proj v h • v := rfl

lemma perp_self (hv : 0 < ‖v‖) : perp v v = 0 := by
  rw [perp_eq,proj_self hv,one_smul,sub_self]

lemma perp_inner (hv : 0 < ‖v‖) (h : E) : ⟪v,perp v h⟫ = 0 := by
  rw [perp_eq,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,proj_eq,
    div_mul_cancel₀ _ (pow_ne_zero _ hv.ne'),sub_self]

lemma perp_pair (hv : 0 < ‖v‖) (a b : E) :
    ⟪perp v a,perp v b⟫ = ⟪a,b⟫ - ⟪v,a⟫ * ⟪v,b⟫ / ‖v‖^2 := by
  rw [perp_eq v a,inner_sub_left,real_inner_smul_left,perp_inner hv,mul_zero,sub_zero,
    perp_eq,inner_sub_right,real_inner_smul_right,real_inner_comm v a,proj_eq]
  ring

lemma perp_sq (hv : 0 < ‖v‖) (a : E) :
    ‖perp v a‖^2 = ‖a‖^2 - ⟪v,a⟫^2/‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,perp_pair hv,real_inner_self_eq_norm_sq,pow_two ⟪v,a⟫]

lemma exchange (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    ‖v‖ * ‖perp v (v-w)‖ = ‖w‖ * ‖perp w (v-w)‖ := by
  rw [map_sub,map_sub,perp_self hv,perp_self hw,zero_sub,sub_zero,norm_neg]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,perp_sq hv,perp_sq hw,real_inner_comm w v]
  field_simp

lemma angle (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (hwv : 0 ≤ ⟪v,w⟫) :
    0 ≤ 1 - ⟪v,w⟫ / (‖v‖*‖w‖) ∧
    1 - ⟪v,w⟫ / (‖v‖*‖w‖) ≤ ‖perp v (v-w)‖^2 / ‖w‖^2 := by
  have a : ⟪v,w⟫ / (‖v‖*‖w‖) ≤ 1 :=
    (div_le_one (by positivity)).mpr (real_inner_le_norm v w)
  have b : 0 ≤ ⟪v,w⟫ / (‖v‖*‖w‖) := div_nonneg hwv (by positivity)
  refine ⟨sub_nonneg.mpr a,?_⟩
  rw [map_sub,perp_self hv,zero_sub,norm_neg,perp_sq hv]
  have e : (‖w‖^2 - ⟪v,w⟫^2 / ‖v‖^2) / ‖w‖^2 =
      1 - (⟪v,w⟫ / (‖v‖*‖w‖))^2 := by field_simp
  rw [e]
  nlinarith

lemma perp_compare (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) (h : E) :
    ‖perp v h‖ ≤ ‖perp w h‖ + ‖h‖ / ‖w‖ * ‖perp v (v-w)‖ := by
  have e : perp v h = perp v (perp w h) - proj w h • perp v (v-w) := by
    rw [perp_eq w h,map_sub,map_smul,map_sub,perp_self hv]
    module
  rw [e]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (proj_residual hv _) (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hw).mpr (proj_bound hw _)) (norm_nonneg _))

end Hull.Newton
#print axioms Hull.Newton.angle
#print axioms Hull.Newton.perp_compare
