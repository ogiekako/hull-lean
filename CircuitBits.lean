import CircuitSystem
open ConnLean
noncomputable section
namespace Hull.Tensor

lemma base_bound : base ≤ 2^190 := by norm_num [base]

lemma denominator_bound (k : ℕ) : base^k ≤ 2^(190*k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left base_bound _

lemma limit_bound (k : ℕ) : limit k ≤ 2^(191*k) := by
  rw [limit,pow_mul]
  exact Nat.pow_le_pow_left (by have := base_bound; omega) _

lemma Grid.numerator {x : ℝ} {k : ℕ} (h : Grid k x) :
    ∃ m : ℤ, x*(base:ℝ)^k = m ∧ |m| ≤ 2^(381*k) := by
  obtain ⟨m,eq⟩ := h.1
  refine ⟨m,eq,?_⟩
  have p : 0 < (base:ℝ) := by exact_mod_cast base_pos
  have b : limit k * base^k ≤ 2^(381*k) := by
    apply (Nat.mul_le_mul (limit_bound k) (denominator_bound k)).trans
    rw [← pow_add,← Nat.add_mul]
  have r : |(m:ℝ)| ≤ 2^(381*k) := by
    rw [← eq,abs_mul,abs_of_pos (pow_pos p k)]
    exact (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans (by exact_mod_cast b)
  exact_mod_cast r

lemma allowance_bound (a n L : ℕ) :
    2*allowance a n L ≤ 2^(a+3+(24+191*L)*n) := by
  have h : 2*3*a ≤ 2^(a+3) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n := a)
    omega
  have b : 1+2^23*limit L ≤ 2^(24+191*L) := by
    rw [pow_add]
    have t := limit_bound L
    have p : 0 < 2^(191*L) := by positivity
    omega
  rw [allowance,← Nat.mul_assoc,← Nat.mul_assoc,pow_add,pow_mul (2:ℕ) (24+191*L)]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left b _)

end Hull.Tensor
#print axioms Hull.Tensor.Grid.numerator
#print axioms Hull.Tensor.allowance_bound
