import NewtonChain
import RestrictedSolve
import WeightError
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton.Model

variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

theorem solve_update {L θ η : ℝ} {x : Vec ι} {e : κ → ℝ}
    (b : m.LocalBound x L) (pos : ∀ d, d ≠ 0 → 0 < ‖m.J x d‖)
    (ht : 0 ≤ θ) (small : θ ≤ 1/2) (err : ∀ i, |e i| ≤ θ) (fine : 8*θ*L^2 ≤ η)
    (H : Form ι) (g : Force ι)
    (hess : ∀ d h, H d h = ⟪m.J x d,m.J x h⟫ -
      ∑ i, e i * bend (m.v x i) (m.B i d) (m.B i h))
    (grad : ∀ h, g h = m.grad x h - ∑ i, e i * slope (m.v x i) (m.B i h))
    (s : Finset ι) : m.Update η s x (x + solve H g s) := by
  have hp (d) (hd : d ≠ 0) : 0 < H d d := by
    rw [hess,real_inner_self_eq_norm_sq,sub_pos]
    have t (i) : e i * bend (m.v x i) (m.B i d) (m.B i d) ≤
        (1/2:ℝ) * m.q x d i ^ 2 := by
      rw [← size_sq]
      exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (err i)).trans small)
        (sq_nonneg _)
    have u := Finset.sum_le_sum (s:=Finset.univ) fun i _ => t i
    rw [← Finset.mul_sum] at u
    linarith only [u,m.sum_sq x d,sq_pos_of_pos (pos d hd)]
  obtain ⟨act,eq⟩ := solve_spec H g hp s
  apply m.weighted_update b _ ht small err fine
  refine ⟨act,fun h hh => ?_⟩
  have a := eq h hh
  rw [hess,grad] at a
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [a]

theorem solve_chain {L θ η a R ε : ℝ} {k : ℕ}
    (e : Vec ι → κ → ℝ) (H : Vec ι → Form ι) (g : Vec ι → Force ι)
    (bounds : ∀ x, ‖x‖ ≤ 1/8 → m.LocalBound x L)
    (pos : ∀ x, ‖x‖ ≤ 1/8 → ∀ d, d ≠ 0 → 0 < ‖m.J x d‖)
    (ht : 0 ≤ θ) (half : θ ≤ 1/2) (err : ∀ x, ‖x‖ ≤ 1/8 → ∀ i, |e x i| ≤ θ)
    (weight : 8*θ*L^2 ≤ η)
    (hess : ∀ x, ‖x‖ ≤ 1/8 → ∀ d h, H x d h = ⟪m.J x d,m.J x h⟫ -
      ∑ i, e x i * bend (m.v x i) (m.B i d) (m.B i h))
    (grad : ∀ x, ‖x‖ ≤ 1/8 → ∀ h, g x h = m.grad x h -
      ∑ i, e x i * slope (m.v x i) (m.B i h))
    (ha : 0 < a) (low : ∀ x, a * ‖x‖ ≤ ‖m.A x‖)
    (high : ∀ i, ‖m.A (axis i)‖ ≤ R)
    (tiny : 129*η ≤ a*ε) (fine : tailError k * R ≤ η)
    (small : (2+(Fintype.card ι:ℝ))^(Fintype.card ι) *
      (growth (Fintype.card ι)^(Fintype.card ι)*ε) ≤ 1/16777216)
    (x : Vec ι) (start : ((Fintype.card ι:ℝ)+1)*‖x‖ ≤ ε) :
    ∃ path : List (Finset ι), path.length = Fintype.card ι ∧
      a * ‖path.foldl (fun t s => (fun y => y + solve (H y) (g y) s)^[k] t) x‖ ≤ 129*η :=
  converge m (fun s y => y + solve (H y) (g y) s)
    (fun s y hy => m.solve_update (bounds y hy) (pos y hy) ht half (err y hy)
      weight (H y) (g y) (hess y hy) (grad y hy) s)
    ha low high (le_trans (by positivity) weight) tiny fine small x start

end Hull.Newton.Model
#print axioms Hull.Newton.Model.solve_chain
