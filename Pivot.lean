import Hull
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Hull.Newton

abbrev Vec (ι : Type) := ι → ℝ
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def axis (i : ι) : Vec ι := Pi.single i 1

lemma norm_axis (i : ι) : ‖axis i‖ = 1 := by rw [axis,Pi.norm_single,norm_one]

lemma expand (x : Vec ι) : ∑ i, x i • axis i = x := by
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,axis] using (Pi.basisFun ℝ ι).sum_repr x

lemma columns (A : Vec ι →ₗ[ℝ] E) {r : ℝ} (b : ∀ i, ‖A (axis i)‖ ≤ r) (x : Vec ι) :
    ‖A x‖ ≤ Fintype.card ι * ‖x‖ * r := by
  conv => lhs; rw [← expand x,map_sum]
  apply (norm_sum_le _ _).trans
  have h (i) : ‖A (x i • axis i)‖ ≤ ‖x‖*r := by
    rw [map_smul,norm_smul]
    exact mul_le_mul (norm_le_pi_norm x i) (b i) (norm_nonneg _) (norm_nonneg _)
  simpa [mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

def proj (v : E) := (‖v‖^2)⁻¹ • innerₗ E v

lemma proj_eq (v x : E) : proj v x = ⟪v,x⟫ / ‖v‖^2 := by
  simp [proj,div_eq_inv_mul]

lemma proj_self {v : E} (h : 0 < ‖v‖) : proj v v = 1 := by
  rw [proj_eq,real_inner_self_eq_norm_sq,div_self (pow_ne_zero _ h.ne')]

lemma proj_bound {v : E} (h : 0 < ‖v‖) (x : E) : |proj v x| * ‖v‖ ≤ ‖x‖ := by
  rw [proj_eq,abs_div,abs_of_pos (pow_pos h 2),div_mul_eq_mul_div,div_le_iff₀ (pow_pos h 2)]
  apply (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) h.le).trans
  exact le_of_eq (by ring)

lemma proj_residual {v : E} (h : 0 < ‖v‖) (x : E) : ‖x - proj v x • v‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v x,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have e : proj v x * ‖v‖^2 = ⟪v,x⟫ := by
    rw [proj_eq,div_mul_cancel₀ _ (pow_ne_zero _ h.ne')]
  rw [← e]
  nlinarith [sq_nonneg (proj v x * ‖v‖)]

def Supported (s : Finset ι) (x : Vec ι) := ∀ i ∉ s, x i = 0

structure Pivot (A : Vec ι →ₗ[ℝ] E) (s : Finset ι) (r C : ℝ) where
  Q : Vec ι →ₗ[ℝ] Vec ι
  keep : ∀ x i, i ∉ s → Q x i = x i
  kill : ∀ i ∈ s, Q (axis i) = 0
  contract : ∀ x, ‖A (Q x)‖ ≤ ‖A x‖
  small : ∀ x, ‖Q x‖ ≤ C * ‖x‖
  inverse : ∀ x, r * ‖x - Q x‖ ≤ C * ‖A x‖
  bound : ∀ i, ‖A (Q (axis i))‖ ≤ r

namespace Pivot
variable {A : Vec ι →ₗ[ℝ] E} {s : Finset ι} {r C : ℝ}

def start (b : ∀ i, ‖A (axis i)‖ ≤ r) : Pivot A ∅ r 1 where
  Q := LinearMap.id
  keep _ _ _ := rfl
  kill _ h := by simp at h
  contract _ := le_rfl
  small _ := by simp
  inverse _ := by simp
  bound := b

lemma active (p : Pivot A s r C) {x : Vec ι} (hx : Supported s x) :
    r * ‖x‖ ≤ C * ‖A x‖ := by
  have e : p.Q x = 0 := by
    rw [← expand x,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i ∈ s
    · rw [map_smul,p.kill i h,smul_zero]
    rw [hx i h,zero_smul,map_zero]
  simpa only [e,sub_zero] using p.inverse x

end Pivot
end Hull.Newton
#print axioms Hull.Newton.Pivot.active
