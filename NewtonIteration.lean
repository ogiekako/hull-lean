import NewtonStep
noncomputable section
namespace Hull.Newton

def tailError (k : ℕ) : ℝ := (1/2:ℝ)^(2^k) / 16384

lemma tail_bound (k : ℕ) : 0 ≤ tailError k ∧ tailError k ≤ 1/32768 := by
  unfold tailError
  have h : (1/2:ℝ)^(2^k) ≤ (1/2:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
  rw [pow_one] at h
  exact ⟨by positivity,by linarith⟩

lemma tail_next (k : ℕ) : tailError (k+1) = 16384*tailError k^2 := by
  unfold tailError
  rw [pow_succ, pow_mul]
  ring

lemma quadratic {a x y : ℝ} (k : ℕ) (ha : 0 ≤ a) (small : a ≤ 1/16384)
    (hx : 0 ≤ x) (le : x ≤ a + tailError k)
    (step : y ≤ a/2 + 3072*x^2) : y ≤ a + tailError (k+1) := by
  rw [tail_next]
  have t := pow_le_pow_left₀ hx le 2
  nlinarith [sq_nonneg (a - tailError k),sq_nonneg (tailError k)]

namespace Model
variable {ι κ E F G : Type} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (m : Model ι κ E F G)

structure Stage (s : Finset ι) (D η : ℝ) (x y : Vec ι) : Prop where
  pos : 0 < D
  tol : 0 ≤ η
  inv : ∀ h, Supported s h → ‖h‖ ≤ D * ‖m.A h‖
  center : ‖y‖ ≤ 1/16
  small : 128 * D * (‖m.A y‖ + η) ≤ 1/16384
  active : Supported s (x-y)
  close : D * ‖m.A (x-y)‖ ≤ 1/32768

namespace Stage
variable {m : Model ι κ E F G} {s : Finset ι} {D η : ℝ} {x y : Vec ι}
    (a : m.Stage s D η x y) {step : Vec ι → Vec ι}
    (ok : ∀ t, ‖t‖ ≤ 1/8 → m.Update η s t (step t))

include a ok in
theorem iterate (k : ℕ) :
    let t := step^[k] x
    Supported s (t-y) ∧ D * ‖m.A (t-y)‖ ≤ 128*D*(‖m.A y‖+η) + tailError k := by
  have hd := a.pos
  have he := a.tol
  have hp : 0 ≤ 128*D*(‖m.A y‖+η) := by positivity
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨a.active,by rw [show tailError 0 = 1/32768 by norm_num [tailError]]; linarith [a.close]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let t := step^[k] x
    obtain ⟨act,le⟩ := ih
    have close : D * ‖m.A (t-y)‖ ≤ 1/32 := by
      unfold t; linarith [a.small,(tail_bound k).2]
    have hx : ‖t‖ ≤ 1/8 := by
      have b : ‖t-y‖ ≤ D * ‖m.A (t-y)‖ := a.inv _ act
      linarith [a.center,norm_le_norm_sub_add t y]
    have u := ok t hx
    refine ⟨?_,quadratic k hp a.small (by positivity) le ?_⟩
    · change Supported s (step t-y)
      rw [show step t-y = step t-t+(t-y) by abel]
      intro j hj; rw [Pi.add_apply,u.1 j hj,act j hj,zero_add]
    have b : D*‖m.A y‖ ≤ 1/32 := by
      nlinarith [a.small]
    have e := m.one_step he hd.le a.inv a.center b act close u
    change D*‖m.A (step t-y)‖ ≤ _
    unfold t at *
    linarith only [mul_le_mul_of_nonneg_left e hd.le,mul_nonneg hd.le he,
      mul_nonneg hd.le (norm_nonneg (m.A y))]

include a ok in
theorem finish (k : ℕ) (fine : tailError k ≤ D*η) :
    let t := step^[k] x
    ‖t‖ ≤ ‖y‖ + D * (128*‖m.A y‖+129*η) ∧ ‖m.A t‖ ≤ 129 * (‖m.A y‖ + η) := by
  obtain ⟨act,le⟩ := a.iterate ok k
  let t := step^[k] x
  have b : ‖m.A (t-y)‖ ≤ 128*‖m.A y‖+129*η := by
    apply (mul_le_mul_iff_right₀ a.pos).mp
    unfold t; linarith
  have e := (a.inv _ act).trans (mul_le_mul_of_nonneg_left b a.pos.le)
  dsimp only
  constructor
  · linarith only [e,norm_le_norm_sub_add (step^[k] x) y]
  rw [map_sub] at b
  change ‖m.A t‖ ≤ _
  linarith only [b,norm_le_norm_sub_add (m.A t) (m.A y)]

end Stage
end Model
end Hull.Newton
#print axioms Hull.Newton.Model.Stage.finish
