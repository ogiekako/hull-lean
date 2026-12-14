import CircuitPhase
open ConnLean
noncomputable section
namespace Hull.Tensor

theorem valid_small {m j : ℕ} {x : ℤ} {a : ℝ} (hj : j ≤ m) (h : Valid m j x a) :
    Small a := by
  apply small_of_bound
  have t := (stage hj).size h.2 (h.1.trans (height_mono hj))
  unfold tiny
  linarith [unit_small m j,abs_nonneg a]

theorem phase_sign (C : SLP) (b : Bool) :
    0 ≤ phase C b ↔ (PosSLP.Accepted C ↔ b = true) := by
  let m := C.numGates+2
  have hs := (unit_range m m).1
  have e : err m m < 1 := by linarith [err_bound (le_refl m)]
  have d : |phase C b-unitAt m m*(claim C b:ℝ)| ≤ unitAt m m*err m m :=
    (phase_valid C b).2
  have lt := d.trans_lt (mul_lt_of_lt_one_right hs e)
  unfold PosSLP.Accepted
  by_cases p : (0 < C.eval ↔ b = true)
  · have c : (1:ℝ) ≤ claim C b := by
      exact_mod_cast (show (1:ℤ) ≤ claim C b by cases b <;> simp [claim] at * <;> omega)
    exact iff_of_true (by linarith [abs_lt.mp lt,mul_le_mul_of_nonneg_left c hs.le]) p
  · have c : (claim C b:ℝ) ≤ -1 := by
      exact_mod_cast (show claim C b ≤ (-1:ℤ) by cases b <;> simp [claim] at * <;> omega)
    exact iff_of_false (by linarith [abs_lt.mp lt,mul_le_mul_of_nonneg_left c hs.le]) p

def Read (u : ℂ) (l k : ℝ) := 0 ≤ l ∧ 0 ≤ k ∧ l*u.re = 1 ∧ l*u.im = k

lemma Read.nonneg {a l k : ℝ} (h : Read (z a) l k) : 0 ≤ a := by
  obtain ⟨hl,hk,eq,rfl⟩ := h
  have lp : 0 < l := lt_of_le_of_ne hl (by rintro rfl; simp at eq)
  have im := nonneg_of_mul_nonneg_right hk lp
  simp only [z,circle,one_pow,mul_one] at im
  rw [le_div_iff₀ (by positivity : 0 < 1+a^2)] at im
  linarith

lemma read_iff {a : ℝ} (h : Small a) :
    (∃ l k, Read (z a) l k ∧ l+k ≤ 3) ↔ 0 ≤ a := by
  have p : 0 < 1+a^2 := by positivity
  have g : 0 ≤ (z a).im ↔ 0 ≤ a := by
    simp only [z,circle,one_pow,mul_one]
    rw [le_div_iff₀ p]; constructor <;> intro <;> linarith
  have d : ‖1-z a‖ ≤ 1/4 := h.2.trans (by norm_num [tiny])
  have r : 1/2 ≤ (z a).re := by
    have t := (Complex.abs_re_le_norm _).trans d
    rw [Complex.sub_re,Complex.one_re] at t
    linarith [abs_le.mp t]
  have i : (z a).im ≤ 1/2 := by
    have t := (Complex.abs_im_le_norm _).trans d
    rw [Complex.sub_im,Complex.one_im] at t
    linarith [abs_le.mp t]
  have rp : 0 < (z a).re := by linarith
  constructor
  · rintro ⟨l,k,hk,_⟩
    exact hk.nonneg
  · intro ha
    refine ⟨1/(z a).re,1/(z a).re*(z a).im,
      ⟨by positivity,mul_nonneg (by positivity) (g.mpr ha),div_mul_cancel₀ _ rp.ne',rfl⟩,?_⟩
    rw [div_mul_eq_mul_div,← add_div,div_le_iff₀ rp]
    linarith

theorem circuit_read (C : SLP) (b : Bool) :
    (∃ l k, Read (z (phase C b)) l k ∧ l+k ≤ 3) ↔ (PosSLP.Accepted C ↔ b = true) :=
  (read_iff (valid_small le_rfl (phase_valid C b))).trans (phase_sign C b)

end Hull.Tensor
#print axioms Hull.Tensor.circuit_read
