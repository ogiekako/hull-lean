import NewtonStep
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton.Model

variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

variable {θ L : ℝ} {x d : Vec ι}

structure LocalBound (x : Vec ι) (L : ℝ) : Prop where
  near : ‖x‖ ≤ 1/8
  cost : ‖m.R x‖ ≤ L
  blocks : ∀ h, ∑ i, ‖m.B i h‖ ≤ L * ‖m.J x h‖
  ratio : ∀ h, ‖m.J x h‖ ≤ L * ‖m.A h‖

def Weighted (s : Finset ι) (x d : Vec ι) (e : κ → ℝ) :=
  Supported s d ∧ ∀ h, Supported s h →
    ⟪m.J x d,m.J x h⟫ + m.grad x h = ∑ i, e i *
      (slope (m.v x i) (m.B i h) + bend (m.v x i) (m.B i d) (m.B i h))

lemma residual_le {s : Finset ι} {e : κ → ℝ} (b : m.LocalBound x L)
    (solve : m.Weighted s x d e) (ht : 0 ≤ θ) (err : ∀ i, |e i| ≤ θ)
    {h : Vec ι} (hh : Supported s h) :
    |⟪m.J x d,m.J x h⟫ + m.grad x h| ≤ θ * ((L + ‖m.J x d‖) * ‖m.J x h‖) := by
  rw [solve.2 h hh]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have t (i) : |e i * (slope (m.v x i) (m.B i h) +
      bend (m.v x i) (m.B i d) (m.B i h))| ≤
      θ * (‖m.B i h‖ + m.q x d i * m.q x h i) := by
    rw [abs_mul]
    exact mul_le_mul (err i) ((abs_add_le ..).trans
      (add_le_add (slope_bound (m.near b.near i).1 _) (bend_bound ..))) (abs_nonneg _) ht
  apply (Finset.sum_le_sum fun i _ => t i).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (b.blocks h) (m.cross x d h)) ht

lemma local_grad (b : m.LocalBound x L) (h : Vec ι) :
    |m.grad x h| ≤ 3*L*‖m.J x h‖ := by
  have r : ‖m.R h‖ ≤ ‖m.J x h‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have c := (abs_real_inner_le_norm (m.R x) (m.R h)).trans
    (mul_le_mul b.cost r (norm_nonneg _) ((norm_nonneg _).trans b.cost))
  have t (i) : |slope (m.v x i) (m.B i h) - slope (m.u i) (m.B i h)| ≤
      ‖m.B i h‖ + ‖m.B i h‖ :=
    (abs_sub ..).trans (add_le_add (slope_bound (m.near b.near i).1 _)
      (slope_bound (m.positive i) _))
  have u := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => t i)
  rw [Finset.sum_add_distrib] at u
  unfold grad
  apply (abs_add_le ..).trans
  linarith only [u,c,b.blocks h]

lemma weighted_update {s : Finset ι} {e : κ → ℝ} {η : ℝ} (b : m.LocalBound x L)
    (solve : m.Weighted s x d e) (ht : 0 ≤ θ) (small : θ ≤ 1/2)
    (err : ∀ i, |e i| ≤ θ) (fine : 8*θ*L^2 ≤ η) :
    m.Update η s x (x+d) := by
  have lp := (norm_nonneg _).trans b.cost
  have z := m.residual_le b solve ht err solve.1
  rw [real_inner_self_eq_norm_sq] at z
  have u := z.trans (mul_le_mul_of_nonneg_right small (by positivity))
  have g := (neg_le_abs (m.grad x d)).trans (m.local_grad b d)
  have t : ‖m.J x d‖ ≤ 7*L := by
    by_contra! bad
    have pos : 0 < ‖m.J x d‖ := lt_of_le_of_lt (by positivity) bad
    nlinarith only [mul_pos (sub_pos.mpr bad) pos,g,(le_abs_self _).trans u]
  unfold Update
  rw [add_sub_cancel_left]
  refine ⟨solve.1,fun h hh => (m.residual_le b solve ht err hh).trans ?_⟩
  calc
    _ ≤ θ * ((L + 7*L) * (L * ‖m.A h‖)) := by
      have := b.ratio h
      gcongr
    _ = 8*θ*L^2*‖m.A h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right fine (norm_nonneg _)

end Hull.Newton.Model
#print axioms Hull.Newton.Model.weighted_update
