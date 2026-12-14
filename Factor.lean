import Curvature
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton

variable {ι κ E F : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Target (κ E F : Type) := WithLp 2 (F × PiLp 2 (fun _ : κ => E))

def factorMap (w : κ → E) (B : κ → Vec ι →ₗ[ℝ] E) (R : Vec ι →ₗ[ℝ] F) :
    Vec ι →ₗ[ℝ] Target κ E F :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    (R.prod ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
      (LinearMap.pi fun i => (Real.sqrt ‖w i‖)⁻¹ • ((perp (w i)).comp (B i)))))

def assemble (u : κ → E) (B : κ → Vec ι →ₗ[ℝ] E) (R : Vec ι →ₗ[ℝ] F)
    (pos : ∀ i, 0 < ‖u i‖) (scale : ∀ i x, ‖B i x‖ ≤ 2 * ‖x‖ * ‖u i‖) :
    Model ι κ E F (Target κ E F) where
  u := u
  B := B
  R := R
  J x := factorMap (fun i => u i + B i x) B R
  positive := pos
  scale := scale
  factor x h k := by
    rw [WithLp.prod_inner_apply,PiLp.inner_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    let w := u i + B i x
    change ⟪(Real.sqrt ‖w‖)⁻¹ • perp w (B i h),
      (Real.sqrt ‖w‖)⁻¹ • perp w (B i k)⟫ = bend w _ _
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← mul_inv,
      Real.mul_self_sqrt (norm_nonneg _),bend,inv_mul_eq_div]

end Hull.Newton
#print axioms Hull.Newton.assemble
