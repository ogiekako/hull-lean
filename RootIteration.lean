import Hull
noncomputable section
namespace Hull.Newton

def dyadic (n j : ℕ) : ℝ := 2^j / 2^n

lemma bracket {r : ℝ} {n : ℕ} (lo : ((2:ℝ)^n)⁻¹ ≤ r) (hi : r ≤ 2^n) :
    ∃ j ≤ 2*n, r ≤ dyadic n j ∧ dyadic n j ≤ 2*r := by
  have ex : ∃ j, r ≤ dyadic n j := by
    refine ⟨2*n,hi.trans_eq ?_⟩
    rw [dyadic,two_mul,pow_add,mul_div_cancel_right₀ _ (by positivity)]
  have pos := lt_of_lt_of_le (by positivity) lo
  refine ⟨Nat.find ex,Nat.find_min' ex (hi.trans_eq ?_),Nat.find_spec ex,?_⟩
  · rw [dyadic,two_mul,pow_add,mul_div_cancel_right₀ _ (by positivity)]
  generalize eq : Nat.find ex = j
  cases j with
  | zero => rw [dyadic,pow_zero,one_div]; linarith
  | succ j =>
    have t := lt_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))
    rw [dyadic,pow_succ]
    unfold dyadic at t
    rw [mul_div_right_comm]; linarith

def heron (a x : ℝ) : ℝ := (x + a/x)/2
def fraction (k : ℕ) : ℝ := (1/2:ℝ)^(2^k)

lemma heron_error {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) (b : x ≤ 2*r) (k : ℕ) :
    let y := (heron (r^2))^[k] x
    r ≤ y ∧ y - r ≤ 2 * fraction k * r := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨hx,by rw [show fraction 0 = 1/2 by norm_num [fraction]]; linarith⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let y := (heron (r^2))^[k] x
    have hy : r ≤ y := ih.1
    have hp := hr.trans_le hy
    have e : heron (r^2) y - r = (y-r)^2/(2*y) := by
      unfold heron; field_simp; ring
    change r ≤ heron (r^2) y ∧ heron (r^2) y - r ≤ _
    constructor
    · exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ (y-r)^2/(2*y)))
    rw [e,div_le_iff₀ (by positivity)]
    have f : fraction (k+1) = fraction k ^ 2 := by unfold fraction; rw [pow_succ,pow_mul]
    rw [f]
    apply (pow_le_pow_left₀ (sub_nonneg.mpr hy) ih.2 2).trans
    linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ fraction k^2*r)]

def inverseRoot (a x : ℝ) (k : ℕ) := ((heron a)^[k] x)⁻¹

theorem inverseRoot_error {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) (b : x ≤ 2*r) (k : ℕ) :
    |1 - inverseRoot (r^2) x k * r| ≤ 2 * fraction k := by
  obtain ⟨l,u⟩ := heron_error hr hx b k
  unfold inverseRoot
  rw [inv_mul_eq_div,← div_self (hr.trans_le l).ne',← sub_div]
  rw [abs_div,abs_of_nonneg (sub_nonneg.mpr l),abs_of_pos (hr.trans_le l),
    div_le_iff₀ (hr.trans_le l)]
  exact u.trans (mul_le_mul_of_nonneg_left l (by unfold fraction; positivity))

end Hull.Newton
#print axioms Hull.Newton.bracket
#print axioms Hull.Newton.inverseRoot_error
