import IntegerSystem
open ConnLean
namespace Hull.IntCBP

lemma nat_size (n : ℕ) : n ≤ 2^(encNat n).length :=
  (lt_two_pow_natBitLen n).le.trans (Nat.pow_le_pow_right (by decide) (natBitLen_le_encNat_length n))

lemma int_size (z : ℤ) : z.natAbs ≤ 2^(encInt z).length :=
  (nat_size _).trans (Nat.pow_le_pow_right (by decide) (by simp [encInt]))

lemma gaussian_size (z : GaussianInt) {n : ℕ} (h : (encGaussianInt z).length ≤ n) :
    z.re.natAbs ≤ 2^n ∧ z.im.natAbs ≤ 2^n := by
  rw [encGaussianInt,List.length_append] at h
  exact ⟨(int_size _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (int_size _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma member_size {α : Type} {n : ℕ} (e : α → List Bool) (v : Fin n → α) (i : Fin n) :
    (e (v i)).length ≤ (encFinFun e v).length :=
  encList_mem_length_le e (List.mem_ofFn.mpr ⟨i,rfl⟩)

variable (p : IntCBP)

lemma shape : p.cols ≤ p.code.length ∧ p.rows ≤ p.code.length ∧ p.cap ≤ 2^p.code.length := by
  have h := encList_length_ge encGaussianInt (List.ofFn p.rhs)
  rw [List.length_ofFn] at h
  have z := nat_size p.cap
  simp only [code,List.length_append,encUnary,List.length_replicate,List.length_cons,
    List.length_nil,encFinFun]
  exact ⟨by omega,by omega,z.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma mat_size (i : Fin p.rows) (j : Fin p.cols) :
    (p.mat i j).re.natAbs ≤ 2^p.code.length ∧ (p.mat i j).im.natAbs ≤ 2^p.code.length := by
  apply gaussian_size
  apply ((member_size encGaussianInt (p.mat i) j).trans
    (member_size (encFinFun encGaussianInt) p.mat i)).trans
  simp only [code,List.length_append]; omega

lemma rhs_size (i : Fin p.rows) :
    (p.rhs i).re.natAbs ≤ 2^p.code.length ∧ (p.rhs i).im.natAbs ≤ 2^p.code.length := by
  apply gaussian_size
  apply (member_size encGaussianInt p.rhs i).trans
  simp only [code,List.length_append]; omega

end Hull.IntCBP
#print axioms Hull.IntCBP.mat_size
