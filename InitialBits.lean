import CBPWitness
noncomputable section
namespace Hull.IntCBP
open Newton

def gridBits (m : ℕ) := 24 + (m+2)*m + (9 + (m+2)*m + (m+1))*m
def gridSize (m : ℕ) := m+1 + gridBits m
def initialError (m : ℕ) := ((2:ℝ)^gridBits m)⁻¹

lemma nat_dyadic (m : ℕ) : (m:ℝ) ≤ 2^m := by exact_mod_cast Nat.lt_two_pow_self.le

lemma grid_start (m : ℕ) : ((m:ℝ)+1)*((2:ℝ)^gridSize m)⁻¹ ≤ initialError m := by
  rw [gridSize,pow_add,mul_inv,← mul_assoc,initialError]
  apply mul_le_of_le_one_left (by positivity)
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  simpa using nat_dyadic (m+1)

lemma grid_small (m : ℕ) :
    (2+(m:ℝ))^m * (growth m^m*initialError m) ≤ 1/16777216 := by
  have u : (2+(m:ℝ))^m ≤ 2^((m+2)*m) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    simpa [add_comm] using nat_dyadic (m+2)
  have v : growth m ≤ 2^(9 + (m+2)*m + (m+1)) := by
    unfold growth
    rw [pow_add,pow_add]
    have t : (m:ℝ)+1 ≤ 2^(m+1) := by simpa using nat_dyadic (m+1)
    exact mul_le_mul (mul_le_mul (by norm_num : (512:ℝ) ≤ 2^9) u (by positivity)
      (by positivity)) t (by positivity) (by positivity)
  have a : 0 ≤ growth m := by unfold growth; positivity
  rw [← mul_assoc,initialError,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,gridBits,pow_add,pow_add,pow_mul 2 (9 + (m+2)*m + (m+1)) m]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul u (pow_le_pow_left₀ a v m) (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 16777216))
  ring_nf
  exact le_rfl

def seedBits (N : ℕ) := precision N + (N+6)

lemma magnitude_bound (N : ℕ) : magnitude N ≤ 2^seedBits N := by
  have h : (radial N:ℝ) ≤ 2 * 2^N := by
    simp only [radial,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=N)]
  have g : 1 ≤ (2:ℝ)^precision N := one_le_pow₀ (by norm_num)
  rw [magnitude,smoothing,tolerance,inv_div,div_inv_eq_mul,seedBits,pow_add,pow_add]
  linarith only [h,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^precision N),
    mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ (2:ℝ)^N),show (0:ℝ) ≤ 2^N by positivity]

end Hull.IntCBP
#print axioms Hull.IntCBP.grid_small
#print axioms Hull.IntCBP.magnitude_bound
