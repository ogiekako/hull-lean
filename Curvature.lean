import BlockCompare
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton

/-- Taylor data in scaled coordinates centered at the optimum. R accounts
    for the linear residual penalty, J factors the Hessian. -/
structure Model (ι κ E F G : Type) [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  u : κ → E
  B : κ → Vec ι →ₗ[ℝ] E
  R : Vec ι →ₗ[ℝ] F
  J : Vec ι → Vec ι →ₗ[ℝ] G
  positive : ∀ i, 0 < ‖u i‖
  scale : ∀ i x, ‖B i x‖ ≤ 2 * ‖x‖ * ‖u i‖
  factor : ∀ x h k, ⟪J x h,J x k⟫ = ⟪R h,R k⟫ +
    ∑ i, bend (u i + B i x) (B i h) (B i k)

namespace Model
variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

abbrev A := m.J 0
def v (x : Vec ι) (i : κ) := m.u i + m.B i x
def q (x h : Vec ι) (i : κ) := size (m.v x i) (m.B i h)
def grad (x h : Vec ι) := ⟪m.R x,m.R h⟫ +
  ∑ i, (slope (m.v x i) (m.B i h) - slope (m.u i) (m.B i h))

lemma norm_eq (x h : Vec ι) : ‖m.J x h‖^2 = ‖m.R h‖^2 + ∑ i, (m.q x h i)^2 := by
  rw [← real_inner_self_eq_norm_sq,m.factor,real_inner_self_eq_norm_sq]
  simp only [q,v,size_sq]

lemma q_le (x h : Vec ι) (i : κ) : m.q x h i ≤ ‖m.J x h‖ := by
  apply (sq_le_sq₀ (size_nonneg ..) (norm_nonneg _)).mp
  rw [norm_eq]
  exact (Finset.single_le_sum (f:=fun i => (m.q x h i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma near {x : Vec ι} (hx : ‖x‖ ≤ 1/8) (i : κ) :
    0 < ‖m.v x i‖ ∧ ‖m.v x i‖ ≤ 2*‖m.u i‖ ∧ ‖m.u i‖ ≤ 2*‖m.v x i‖ := by
  have u := m.positive i
  have b := (m.scale i x).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 * ‖x‖ ≤ 1/4) u.le)
  have t := abs_le.mp (abs_norm_sub_norm_le (m.v x i) (m.u i))
  rw [show m.v x i - m.u i = m.B i x by unfold v; abel] at t
  constructor
  · linarith
  constructor <;> linarith

lemma relative {x : Vec ι} (hx : ‖x‖ ≤ 1/8) (i : κ) (h : Vec ι) :
    ‖m.B i h‖ ≤ 4 * ‖h‖ * ‖m.v x i‖ := by
  apply (m.scale i h).trans
  nlinarith [mul_le_mul_of_nonneg_left (m.near hx i).2.2 (norm_nonneg h)]

lemma compare {x : Vec ι} (hx : ‖x‖ ≤ 1/8) (h : Vec ι) (i : κ) :
    m.q x h i ≤ 2 * (m.q 0 h i + 4*‖h‖ * m.q 0 x i) ∧
    m.q 0 h i ≤ 2 * m.q x h i + 4*‖h‖ * m.q 0 x i := by
  obtain ⟨a,b,c⟩ := m.near hx i
  have e := size_compare a (m.positive i) (m.B i h) b c (m.relative hx i h)
  simpa [q,v] using e

lemma norm_sum {x y h k : Vec ι} {a b : ℝ} (ha : 1 ≤ a)
    (t : ∀ i, m.q y h i ≤ a * m.q k h i + b * m.q 0 x i) :
    ‖m.J y h‖^2 ≤ 2*a^2*‖m.J k h‖^2 + 2*b^2*‖m.A x‖^2 := by
  have e (i) : m.q y h i ^ 2 ≤
      2*a^2*m.q k h i ^ 2 + 2*b^2*m.q 0 x i ^ 2 := by
    apply (pow_le_pow_left₀ (size_nonneg ..) (t i) 2).trans
    nlinarith [sq_nonneg (a*m.q k h i - b*m.q 0 x i)]
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at l
  unfold A
  rw [norm_eq,norm_eq,norm_eq]
  have y : ‖m.R h‖^2 ≤ 2*a^2*‖m.R h‖^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  linarith only [y,l,show 0 ≤ 2*b^2*‖m.R x‖^2 by positivity]

end Model
end Hull.Newton
#print axioms Hull.Newton.Model.compare
