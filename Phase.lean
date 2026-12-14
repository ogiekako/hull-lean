import Chart
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor

def gain (a b : ℝ) := 4/5 * N a b / D a b

lemma mix_eq (a b : ℝ) : mix a b = a*b*gain a b := by unfold mix gain; ring

variable {a b r : ℝ}

lemma chart_bounds (ha : |a| ≤ r) (hb : |b| ≤ r) (hr : r ≤ 1/64) :
    1/2 ≤ 1-a*b ∧ 180 ≤ D a b ∧ |gain a b - 4/5| ≤ 3*r := by
  have rp := (abs_nonneg _).trans ha
  have ab : |a*b| ≤ r/64 := by
    rw [abs_mul,div_eq_mul_one_div]
    exact mul_le_mul ha (hb.trans hr) (abs_nonneg _) rp
  have sum := (abs_add_le a b).trans (add_le_add ha hb)
  have c : |(a+b)*(a*b)| ≤ r/64 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (show |a+b| ≤ 1 by linarith) (abs_nonneg _)).trans
      (by simpa using ab)
  have sq {x : ℝ} (h : |x| ≤ r) : x^2 ≤ r/64 := by
    rw [← sq_abs, sq,div_eq_mul_one_div]
    exact mul_le_mul h (h.trans hr) (abs_nonneg _) rp
  have d : |D a b-200| ≤ 450*r := by
    unfold D
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp sum,abs_le.mp ab,abs_le.mp c,sq ha,sq hb,
      sq (show |a*b| ≤ r by linarith),sq_nonneg a,sq_nonneg b,sq_nonneg (a*b)]
  have n : |N a b-200| ≤ 50*r := by
    unfold N
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp sum,abs_le.mp ab])
  have dp : 180 ≤ D a b := by linarith [abs_le.mp d]
  refine ⟨by linarith [abs_le.mp ab],dp,?_⟩
  have pos : 0 < D a b := by linarith
  rw [gain,div_sub' pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp d,abs_le.mp n,mul_le_mul_of_nonneg_left dp rp]

lemma plus_error (ha : |a| ≤ r) (hb : |b| ≤ r) (hr : r ≤ 1/64) :
    |plus a b| ≤ 4*r ∧ |plus a b - (a+b)| ≤ 4*r^3 := by
  have h := (chart_bounds ha hb hr).1
  have p : 0 < 1-a*b := by linarith
  have rp := (abs_nonneg _).trans ha
  have bnd : |plus a b| ≤ 4*r := by
    rw [plus,abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [abs_add_le a b,mul_le_mul_of_nonneg_left h rp]
  refine ⟨bnd,?_⟩
  rw [show plus a b - (a+b) = plus a b * a * b by unfold plus; field_simp; ring,
    abs_mul,abs_mul,show 4*r^3 = 4*r*r*r by ring]
  gcongr

lemma scale_step (ha : 0 < a) (h : a ≤ 1/64) :
    a^2/2 ≤ mix a a ∧ mix a a ≤ a^2 := by
  have e := abs_le.mp (chart_bounds (abs_le.mpr ⟨by linarith,le_rfl⟩ : |a| ≤ a)
    (by rw [abs_of_pos ha]) h).2.2
  rw [mix_eq,← sq]
  constructor
  · rw [div_eq_mul_one_div]; gcongr; linarith
  · exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)

end Hull.Tensor
#print axioms Hull.Tensor.chart_bounds
#print axioms Hull.Tensor.scale_step
