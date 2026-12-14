import Batch
open scoped ComplexConjugate
noncomputable section
namespace Hull.Calibration

variable {ι R : Type} [Fintype ι] [DecidableEq ι]

abbrev Row (ι : Type) := (ι → ℂ) →ₗ[ℝ] ℝ

def column (L : Row ι) (i : ι) : ℂ := ⟨L (Pi.single i 1), L (Pi.single i Complex.I)⟩

lemma expand_row (L : Row ι) (x : ι → ℂ) :
    L x = ∑ i, ((column L i).re*(x i).re + (column L i).im*(x i).im) := by
  have split (i : ι) : (Pi.single i (x i) : ι → ℂ) =
      (x i).re • (Pi.single i 1 : ι → ℂ) + (x i).im • (Pi.single i Complex.I : ι → ℂ) := by
    funext j
    by_cases e : j = i
    · subst j; simp [Complex.real_smul]
    · simp [Pi.single_eq_of_ne e]
  have sum : x = ∑ i, Pi.single i (x i) := by
    funext j; simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [split]; simp [column,mul_comm]

def doubled (L : Row ι) : Bool × ι → ℂ :=
  fun (s,i) => if s then conj (column L i) else column L i

def pair (x : ι → ℂ) : Bool × ι → ℂ := fun (s,i) => if s then x i else conj (x i)
def average (v : Bool × ι → ℂ) (i : ι) := (v (true,i)+conj (v (false,i)))/2

lemma forward_row (L : Row ι) (x : ι → ℂ) :
    ∑ k, doubled L k * pair x k = 2*(L x : ℂ) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,expand_row,
    Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply Complex.ext <;> simp [doubled,pair,Complex.mul_re,Complex.mul_im] <;> ring

lemma backward_row (L : Row ι) (v : Bool × ι → ℂ) :
    (∑ k, doubled L k * v k).re = 2*L (average v) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,Complex.re_sum,
    expand_row,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [doubled,average,Complex.mul_re]; ring

omit [DecidableEq ι] in
lemma pair_budget {x : ι → ℂ} {T : ℝ} (c : (∑ i, ‖x i‖) ≤ T) :
    (∑ k, ‖pair x k‖) ≤ 2*T := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [pair,ite_true,Bool.false_eq_true,ite_false,Complex.norm_conj]
    linarith

omit [DecidableEq ι] in
lemma average_budget {v : Bool × ι → ℂ} {T : ℝ} (c : (∑ k, ‖v k‖) ≤ 2*T) :
    (∑ i, ‖average v i‖) ≤ T := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at c
    apply le_trans (b := ∑ i, (‖v (true,i)‖+‖v (false,i)‖)/2)
    · apply Finset.sum_le_sum
      intro i _
      simp only [average,norm_div,Complex.norm_ofNat]
      gcongr
      simpa using norm_add_le (v (true,i)) (conj (v (false,i)))
    rw [← Finset.sum_div,Finset.sum_add_distrib]
    linarith

theorem complex_rows (L : R → Row ι) (b : R → ℝ) (T : ℝ) :
    (∃ x, (∀ r, L r x = b r) ∧ (∑ i, ‖x i‖) ≤ T) ↔
    (∃ v : Bool × ι → ℂ, (∀ r, ∑ k, doubled (L r) k * v k = 2*(b r:ℂ)) ∧
      (∑ k, ‖v k‖) ≤ 2*T) := by
  constructor
  · rintro ⟨x,h,c⟩
    refine ⟨pair x,fun r => by rw [forward_row,h],?_⟩
    exact pair_budget c
  · rintro ⟨v,h,c⟩
    refine ⟨average v,fun r => ?_,?_⟩
    · have t := backward_row (L r) v
      rw [h] at t
      simp at t
      linarith
    exact average_budget c

end Hull.Calibration
#print axioms Hull.Calibration.complex_rows
