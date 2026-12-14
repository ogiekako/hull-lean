import CBPGradient
import WeightedSolve
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton

def gramForm {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Vec ι →ₗ[ℝ] E) : Form ι := ((innerₗ E).comp A).compl₂ A

variable (p : IntCBP) (δ : ℝ) (d w : Fin p.cols → ℝ) (y : p.Data)

def forceAt : Force p.Axes :=
  (∑ i, w i • (innerₗ Block (lift (y i) δ)).comp (p.motion d i)) +
  (2/δ) • ∑ i, (innerₗ ℂ (p.error y i)).comp (p.rowMap d i)

def formAt : Form p.Axes :=
  (2/δ) • (∑ i, gramForm (p.rowMap d i)) +
  ∑ i, w i • gramForm ((perp (lift (y i) δ)).comp (p.motion d i))

def relativeError (i : Fin p.cols) := 1 - w i * ‖lift (y i) δ‖

variable {p δ d} {z : p.Data}

lemma Scaling.force_eq (s : p.Scaling δ z d) (minim : ∀ y, p.smooth δ z ≤ p.smooth δ y)
    (x h : Vec p.Axes) :
    p.forceAt δ d w (p.trial d z x) h = s.model.grad x h -
      ∑ i, p.relativeError δ w (p.trial d z x) i *
        Newton.slope (s.model.v x i) (s.model.B i h) := by
  rw [s.gradient minim,derivative,forceAt,add_sub_right_comm,← Finset.sum_sub_distrib]
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,← Finset.mul_sum,div_mul_eq_mul_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [s.block,relativeError,Newton.slope,Newton.slope]
  let u := lift (p.trial d z x i) δ
  have a : 0 < ‖u‖ := s.pos.trans_le (lift_lower _ s.pos)
  change w i * ⟪u,p.motion d i h⟫ = ⟪u,p.motion d i h⟫ / ‖u‖ -
    (1-w i*‖u‖) * (⟪u,p.motion d i h⟫ / ‖u‖)
  field_simp
  ring

lemma Scaling.form_eq (s : p.Scaling δ z d) (x t h : Vec p.Axes) :
    p.formAt δ d w (p.trial d z x) t h = ⟪s.model.J x t,s.model.J x h⟫ -
      ∑ i, p.relativeError δ w (p.trial d z x) i *
        bend (s.model.v x i) (s.model.B i t) (s.model.B i h) := by
  rw [formAt,s.model.factor,add_sub_assoc,← Finset.sum_sub_distrib]
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  · rw [div_mul_eq_mul_div]
    exact (penalty_pair s.pos t h d |>.trans (by rw [← Finset.mul_sum]; rfl)).symm
  apply Finset.sum_congr rfl
  intro i _
  change _ = bend (s.model.v x i) _ _ - _
  rw [s.block,relativeError,bend]
  let u := lift (p.trial d z x i) δ
  let c := ⟪perp u (p.motion d i t),perp u (p.motion d i h)⟫
  have a : 0 < ‖u‖ := s.pos.trans_le (lift_lower _ s.pos)
  change w i * c = c / ‖u‖ - (1-w i*‖u‖) * (c / ‖u‖)
  field_simp
  ring

end Hull.IntCBP
#print axioms Hull.IntCBP.Scaling.form_eq
#print axioms Hull.IntCBP.Scaling.force_eq
