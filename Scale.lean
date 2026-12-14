import GateError
noncomputable section
namespace Hull.Tensor

def scale : ℕ → ℝ
  | 0 => 1/2^80
  | n+1 => mix (scale n) (scale n)

lemma scale_range (n : ℕ) : 0 < scale n ∧ scale n ≤ 1/2^80 := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    have t := scale_step ih.1 (by linarith [ih.2])
    rw [scale]
    exact ⟨(by have := ih.1; positivity : 0 < scale n^2/2).trans_le t.1,t.2.trans (by nlinarith [ih.1,ih.2])⟩

lemma scale_le {m n : ℕ} (h : m ≤ n) : scale n ≤ scale m := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    obtain ⟨p,u⟩ := scale_range n
    rw [scale]
    exact (scale_step p (by linarith)).2.trans ((show scale n^2 ≤ scale n by nlinarith).trans ih)

lemma scale_decay (n : ℕ) : scale n ≤ 1/(2:ℝ)^(80*2^n) := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    obtain ⟨p,u⟩ := scale_range n
    rw [scale,pow_succ,← Nat.mul_assoc,pow_mul (2:ℝ),← one_pow 2 (M := ℝ),← div_pow]
    exact (scale_step p (by linarith)).2.trans (pow_le_pow_left₀ p.le ih _)

def height (m : ℕ) := (2:ℝ)^(2^m)
def warmup (m : ℕ) := 2*m+3
def err (m j : ℕ) := (8*height m)^j * 8192 * height m^3 * scale (warmup m)

lemma height_large (m : ℕ) : 2 ≤ height m := by
  unfold height
  exact le_self_pow₀ (by norm_num) (by positivity)

lemma height_succ (m : ℕ) : height (m+1) = height m ^ 2 := by
  rw [height,height,pow_succ,pow_mul]

lemma height_mono {i j : ℕ} (h : i ≤ j) : height i ≤ height j := by
  unfold height
  gcongr <;> norm_num

lemma capacity (m : ℕ) : (8*height m)^m * height m^3 ≤ (2:ℝ)^(2^warmup m) := by
  have h := height_large m
  have t : 4*m+3 ≤ 2^m*8 := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  have e : 2^m*(2^m*8) = 2^warmup m := by
    rw [warmup,two_mul,pow_add,pow_add, Nat.mul_assoc]; norm_num
  calc
    _ ≤ (height m^4)^m * height m^3 := by
      have : 8*height m ≤ height m^4 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3]) (by linarith)
      gcongr
    _ = height m^(4*m+3) := by rw [pow_add,pow_mul]
    _ ≤ height m^(2^m*8) := pow_le_pow_right₀ (by linarith) t
    _ = _ := by rw [height,← pow_mul,e]

theorem err_bound {m j : ℕ} (h : j ≤ m) : err m j ≤ 1/2^60 := by
  have hp := height_large m
  have sp := (scale_range (warmup m)).1
  let k := 2^warmup m
  have a : (8*height m)^j * height m^3 ≤ (2:ℝ)^k :=
    le_trans (by gcongr; linarith) (capacity m)
  have b : k+73 ≤ 80*k := by have : 0 < k := by unfold k; positivity
                             omega
  calc
    _ = (8*height m)^j * height m^3 * 8192 * scale (warmup m) := by unfold err; ring
    _ ≤ (2:ℝ)^k * 8192 * (1/2^(80*k)) := by
      have := scale_decay (warmup m)
      gcongr
    _ ≤ _ := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b
      rw [pow_add] at t
      field_simp
      linarith

end Hull.Tensor
#print axioms Hull.Tensor.err_bound
