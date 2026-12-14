import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CBPModel
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton

variable {p : IntCBP} {d : Fin p.cols → ℝ} {δ : ℝ} {z : p.Data}

lemma line_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    HasDerivAt (fun t : ℝ => ‖u + t • v‖^2) (2*⟪u,v⟫) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u).norm_sq
  simpa using h

lemma line_rho (hd : 0 < δ) (u v : ℂ) :
    HasDerivAt (fun t : ℝ => rho δ (u + t • v)) (Newton.slope (lift u δ) (lift v 0)) 0 := by
  have h := ((line_sq u v).const_add (δ^2)).sqrt (by positivity)
  rw [Newton.slope,lift_pair,lift_norm]
  simpa [rho,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] using h

lemma trial_error (p : IntCBP) (d : Fin p.cols → ℝ) (z : p.Data) (h : Vec p.Axes) (i) :
    p.error (p.trial d z h) i = p.error z i + p.rowMap d i h := by
  simp only [error,trial,mul_add,Finset.sum_add_distrib,rowMap,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  abel

def derivative (p : IntCBP) (δ : ℝ) (d : Fin p.cols → ℝ) (z : p.Data) (h : Vec p.Axes) :=
  (∑ j, Newton.slope (lift (z j) δ) (lift (p.dir d j h) 0)) +
  (∑ i, 2 * ⟪p.error z i,p.rowMap d i h⟫) / δ

lemma stationary (hd : 0 < δ) (minim : ∀ y, p.smooth δ z ≤ p.smooth δ y)
    (d : Fin p.cols → ℝ) (h : Vec p.Axes) : p.derivative δ d z h = 0 := by
  have a := HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => line_rho hd (z j) (p.dir d j h)
  have b := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => line_sq (p.error z i) (p.rowMap d i h)
  have e : HasDerivAt (fun t : ℝ => p.smooth δ (p.trial d z (t • h)))
      (p.derivative δ d z h) 0 := by
    simp only [smooth,defect,trial_error,map_smul,derivative]
    simpa only [trial,map_smul] using! a.fun_add (b.div_const δ)
  apply IsLocalMin.hasDerivAt_eq_zero _ e
  apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
  intro t _
  have eq : p.trial d z ((0:ℝ) • h) = z := by funext j; simp [trial]
  change p.smooth δ (p.trial d z ((0:ℝ) • h)) ≤ _
  rw [eq]; exact minim _

lemma penalty_pair (hd : 0 < δ) (x h : Vec p.Axes) (d : Fin p.cols → ℝ) :
    ⟪p.penalty d δ x,p.penalty d δ h⟫ =
      (∑ i, 2 * ⟪p.rowMap d i x,p.rowMap d i h⟫) / δ := by
  unfold penalty
  rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt (by positivity),PiLp.inner_apply,← Finset.mul_sum,
    div_mul_eq_mul_div]
  rfl

lemma Scaling.gradient (s : p.Scaling δ z d) (minim : ∀ y, p.smooth δ z ≤ p.smooth δ y)
    (x h : Vec p.Axes) : s.model.grad x h = p.derivative δ d (p.trial d z x) h := by
  have a := stationary s.pos minim d h
  rw [Newton.Model.grad]
  simp only [s.block,Finset.sum_sub_distrib]
  change ⟪p.penalty d δ x,p.penalty d δ h⟫ +
    ((∑ i, Newton.slope (lift (p.trial d z x i) δ) (lift (p.dir d i h) 0)) -
      ∑ i, Newton.slope (lift (z i) δ) (lift (p.dir d i h) 0)) = _
  rw [penalty_pair s.pos]
  unfold derivative at *
  simp only [trial_error,inner_add_left,mul_add,Finset.sum_add_distrib,add_div]
  linarith only [a]

end Hull.IntCBP
#print axioms Hull.IntCBP.Scaling.gradient
