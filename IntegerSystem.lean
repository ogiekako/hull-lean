import CircuitBits
open ConnLean
open scoped Classical
noncomputable section
namespace Hull

/-- Gaussian-integer data for the exact threshold problem. -/
structure IntCBP where
  rows : ℕ
  cols : ℕ
  mat : Fin rows → Fin cols → GaussianInt
  rhs : Fin rows → GaussianInt
  cap : ℕ

def IntCBP.code (p : IntCBP) :=
  encUnary p.cols ++ encFinFun (encFinFun encGaussianInt) p.mat ++
    encFinFun encGaussianInt p.rhs ++ encNat p.cap

def IntCBP.yes (p : IntCBP) :=
  ∃ v : Fin p.cols → ℂ, (∀ r, ∑ i, (p.mat r i).toComplex * v i = (p.rhs r).toComplex) ∧
    (∑ i, ‖v i‖) ≤ (p.cap:ℝ)

def intCBP : Problem := ⟨IntCBP,IntCBP.code,IntCBP.yes⟩

def Short (k : ℕ) (x : GaussianInt) := |x.re| ≤ 2^k ∧ |x.im| ≤ 2^k

def IntCBP.short (p : IntCBP) (k : ℕ) :=
  (∀ r i, Short k (p.mat r i)) ∧ (∀ r, Short k (p.rhs r)) ∧ p.cap ≤ 2^k

lemma Short.mono {k l : ℕ} {x : GaussianInt} (h : Short k x) (le : k ≤ l) : Short l x := by
  have t := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) le
  exact ⟨h.1.trans t,h.2.trans t⟩

namespace Tensor
open Calibration

def factor (k : ℕ) : ℂ := ((base:ℝ)^k : ℝ)

lemma factor_ne (k : ℕ) : factor k ≠ 0 := by
  have p : 0 < (base:ℝ) := by exact_mod_cast base_pos
  unfold factor
  exact_mod_cast (pow_pos p k).ne'

lemma Box.clear {k : ℕ} {x : ℂ} (h : Box k x) :
    ∃ g : GaussianInt, g.toComplex = x * factor k ∧ Short (381*k) g := by
  obtain ⟨a,e,u⟩ := h.1.numerator
  obtain ⟨b,f,v⟩ := h.2.numerator
  refine ⟨⟨a,b⟩,?_,u,v⟩
  apply Complex.ext <;> simp only [GaussianInt.toComplex_re,GaussianInt.toComplex_im,factor,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,e,f]

def budgetBits (a n L : ℕ) := a+3+(24+191*L)*n
def entryBits (a n L : ℕ) := budgetBits a n L + 381*(L+1)

private lemma cast_le {v k : ℕ} (h : v ≤ 2^k) : |(v:ℤ)| ≤ 2^k := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

lemma clear_rhs {A : Type} {n : ℕ} {p : Fin n → Block} (r : Rows A p) (a m L : ℕ) :
    ∃ g : GaussianInt, g.toComplex = 2*(rhs (allowance a m L) r:ℂ) * factor (L+1) ∧
      Short (entryBits a m L) g := by
  let c := allowance a m L
  have e : ∃ t : ℕ, rhs c r = (t:ℝ) ∧ t ≤ c+1 := by
    rcases r with _ | (⟨j,i⟩|⟨i,b⟩)
    · exact ⟨c,rfl,by omega⟩
    · exact ⟨0,by simp [rhs],by omega⟩
    cases b
    · exact ⟨0,by simp [rhs],by omega⟩
    exact ⟨1,by simp [rhs],by omega⟩
  obtain ⟨t,ht,u⟩ := e
  let v := 2*t*base^(L+1)
  have small : v ≤ 2^entryBits a m L := by
    have b : 2*t ≤ 2^(budgetBits a m L + 1) := by
      have h : 2*c ≤ 2^(budgetBits a m L) := allowance_bound a m L
      have q : 2 ≤ 2^budgetBits a m L :=
        le_self_pow₀ (by decide) (by unfold budgetBits; omega)
      rw [pow_succ]; omega
    apply (Nat.mul_le_mul b (denominator_bound (L+1))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold entryBits; omega)
  refine ⟨⟨v,0⟩,?_,?_,by simp⟩
  · change _ = 2*(rhs c r:ℂ) * _
    rw [ht]
    rw [factor,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply Complex.ext <;> simp only [GaussianInt.toComplex_re,GaussianInt.toComplex_im,Complex.ofReal_re,Complex.ofReal_im,Int.cast_zero,v]
    push_cast; rfl
  · exact cast_le small

end Hull.Tensor
#print axioms Hull.Tensor.clear_rhs
