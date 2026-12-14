import ResidualDegree
open ConnLean
noncomputable section
namespace Hull.IntCBP
open Gap

def precision (n : ℕ) := gapBits (3*n+1) (weight n) + 1
def tolerance (n : ℕ) := ((2:ℝ)^precision n)⁻¹

lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity
lemma tolerance_le (n : ℕ) : tolerance n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

variable (p : IntCBP)
local notation "N" => p.code.length

lemma precision_lt : gapBits (Fintype.card p.Vars) (weight N) < precision N := by
  have a : Fintype.card p.Vars ≤ 3*N+1 := by
    simp [Vars]
    have := p.shape.1
    omega
  apply Nat.lt_succ_of_le
  unfold gapBits expBound steps
  gcongr; omega

lemma small_residual {x : p.Assignment} (hx : x ∈ cube p.Vars)
    (h : p.residual x ≤ tolerance N) : p.yes := by
  have t : (2:ℝ)^gapBits (Fintype.card p.Vars) (weight N) * p.residual x < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity))
    rw [tolerance,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) p.precision_lt
  obtain ⟨y,hy,eq⟩ := (tiny_iff p.residual_form (fun x _ => p.residual_nonneg x)).mpr ⟨x,hx,t⟩
  exact p.residual_zero hy eq

/-- Exact decision is unchanged when the threshold is increased by the indicated tolerance. -/
theorem stable : p.yes ↔ ∃ z : Fin p.cols → ℂ, (∀ i, p.error z i = 0) ∧
    (∑ j, ‖z j‖) ≤ p.cap + tolerance N := by
  constructor
  · rintro ⟨z,h,b⟩
    exact ⟨z,fun i => sub_eq_zero.mpr (h i),b.trans (le_add_of_nonneg_right (tolerance_pos _).le)⟩
  rintro ⟨z,h,b⟩
  rcases le_total (∑ j, ‖z j‖) (p.cap:ℝ) with a|a
  · exact ⟨z,fun i => sub_eq_zero.mp (h i),a⟩
  have c : (∑ j, ‖z j‖) ≤ p.radius := by
    simp only [radius,Nat.cast_add,Nat.cast_one]
    exact b.trans (add_le_add le_rfl (tolerance_le N))
  obtain ⟨x,hx,e⟩ := p.witness h c (le_refl 0) (Nat.cast_nonneg _)
  apply p.small_residual hx
  rw [e,add_zero,pow_two]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr a) (by linarith [tolerance_le N])).trans (by linarith)

lemma residual_iff : p.yes ↔ ∃ x ∈ cube p.Vars, p.residual x ≤ tolerance N := by
  constructor
  · rintro ⟨z,h,b⟩
    have u : (p.cap:ℝ) ≤ p.radius := by simp [radius]
    have a : (p.cap:ℝ) - ∑ j, ‖z j‖ ≤ p.radius :=
      (sub_le_self _ (by positivity)).trans u
    obtain ⟨x,hx,e⟩ := p.witness (z:=z) (fun i => sub_eq_zero.mpr (h i)) (b.trans u)
      (sub_nonneg.mpr b) a
    exact ⟨x,hx,by rw [e,add_sub_cancel,sub_self]; simpa using (tolerance_pos N).le⟩
  rintro ⟨x,hx,e⟩
  exact p.small_residual hx e

end Hull.IntCBP
#print axioms Hull.IntCBP.stable
#print axioms Hull.IntCBP.residual_iff
