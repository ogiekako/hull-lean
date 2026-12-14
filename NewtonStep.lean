import Gradient
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Newton.Model

variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

def Update (η : ℝ) (s : Finset ι) (x x' : Vec ι) :=
  Supported s (x'-x) ∧
    ∀ h, Supported s h → |⟪m.J x (x'-x),m.J x h⟫ + m.grad x h| ≤ η * ‖m.A h‖

variable {D : ℝ} {x y x' : Vec ι}

lemma comparable (hx : ‖x‖ ≤ 1/8) (small : D * ‖m.A x‖ ≤ 1/16)
    {h : Vec ι} (b : ‖h‖ ≤ D * ‖m.A h‖) :
    ‖m.J x h‖ ≤ 4 * ‖m.A h‖ ∧ ‖m.A h‖ ≤ 4 * ‖m.J x h‖ := by
  have a : ‖h‖ * ‖m.A x‖ ≤ ‖m.A h‖ / 16 := by
    apply (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right small (norm_nonneg (m.A h))]
  have t := pow_le_pow_left₀ (by positivity) a 2
  have l := m.norm_sum (x:=x) (y:=x) (h:=h) (k:=0) (b:=8*‖h‖)
    (by norm_num : (1:ℝ) ≤ 2) (fun i => by linarith only [(m.compare hx h i).1])
  have u := m.norm_sum (x:=x) (y:=0) (h:=h) (k:=x) (b:=4*‖h‖)
    (by norm_num : (1:ℝ) ≤ 2) (fun i => (m.compare hx h i).2)
  unfold A at *
  constructor <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;>
    nlinarith only [l,u,t,sq_nonneg ‖m.J 0 h‖,sq_nonneg ‖m.J x h‖]

lemma error_bound (hD : 0 ≤ D) (hx : ‖x‖ ≤ 1/8) (hy : ‖y‖ ≤ 1/8)
    (small : D * ‖m.A x‖ ≤ 1/16) (b : ‖x-y‖ ≤ D * ‖m.A (x-y)‖)
    {h : Vec ι} (bh : ‖h‖ ≤ D * ‖m.A h‖) :
    |m.grad x h - m.grad y h - ⟪m.J x (x-y),m.J x h⟫| ≤
      192 * D * ‖m.A (x-y)‖^2 * ‖m.A h‖ := by
  apply (m.remainder hx hy h).trans
  apply le_trans (b:=4*(D*‖m.A (x-y)‖) * (4*‖m.A (x-y)‖ * (4*‖m.A h‖)) +
      8*(D*‖m.A h‖) * (4*‖m.A (x-y)‖)^2)
  · have := (m.comparable hx small b).1
    have := (m.comparable hx small bh).1
    gcongr
  exact le_of_eq (by ring)

theorem one_step {s : Finset ι} {η : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (inv : ∀ h, Supported s h → ‖h‖ ≤ D * ‖m.A h‖)
    (hy : ‖y‖ ≤ 1/16) (small : D * ‖m.A y‖ ≤ 1/32)
    (active : Supported s (x-y)) (close : D * ‖m.A (x-y)‖ ≤ 1/32)
    (step : m.Update η s x x') :
    ‖m.A (x'-y)‖ ≤ 48 * ‖m.A y‖ + 16 * η + 3072 * D * ‖m.A (x-y)‖^2 := by
  let h := x'-y
  have b := inv _ active
  have hx : ‖x‖ ≤ 1/8 := by linarith [norm_le_norm_sub_add x y]
  have a : D * ‖m.A x‖ ≤ 1/16 := by
    rw [map_sub] at close
    linarith [mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (m.A x) (m.A y)) hD]
  have hh : Supported s h := by
    rw [show h = x'-x+(x-y) by unfold h; abel]
    intro j hj
    simp only [Pi.add_apply,step.1 j hj,active j hj,zero_add]
  have bh := inv _ hh
  have est := m.error_bound hD hx (by linarith : ‖y‖ ≤ 1/8) a b bh
  have lo := (abs_le.mp est).1
  have gy : |m.grad y h| ≤ 3*‖m.A y‖*‖m.A h‖ := by
    apply (m.grad_bound (by linarith : ‖y‖ ≤ 1/8) h).trans
    have t := mul_le_mul_of_nonneg_right small (show 0 ≤ ‖m.A y‖*‖m.A h‖ by positivity)
    linarith only [mul_le_mul_of_nonneg_right bh (sq_nonneg ‖m.A y‖),t,
      show 0 ≤ ‖m.A y‖*‖m.A h‖ by positivity]
  have idn : ‖m.J x h‖^2 = ⟪m.J x (x'-x),m.J x h⟫ + ⟪m.J x (x-y),m.J x h⟫ := by
    rw [← real_inner_self_eq_norm_sq,← inner_add_left,← map_add]
    rw [show x'-x+(x-y) = h by unfold h; abel]
  have lower := pow_le_pow_left₀ (norm_nonneg _) (m.comparable hx a bh).2 2
  change ‖m.A h‖ ≤ _
  rcases (norm_nonneg (m.A h)).eq_or_lt with e|e
  · rw [← e]; positivity
  apply (mul_le_mul_iff_left₀ e).mp
  linarith only [lo,(abs_le.mp gy).1,idn,lower,(abs_le.mp (step.2 h hh)).2]

end Hull.Newton.Model
#print axioms Hull.Newton.Model.one_step
