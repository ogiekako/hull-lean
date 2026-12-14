import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Hull
open Matrix
noncomputable section
namespace Hull.Hoffman

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℕ}

lemma dot_bound {x y : ι → ℝ} {b c : ℝ}
    (a : ∀ i, |x i| ≤ b) (d : ∀ i, |y i| ≤ c) :
    |x ⬝ᵥ y| ≤ Fintype.card ι * (b*c) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have t (i : ι) : |x i*y i| ≤ b*c := by
    rw [abs_mul]
    exact mul_le_mul (a i) (d i) (abs_nonneg _) ((abs_nonneg _).trans (a i))
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)

lemma gram_unit [DecidableEq ι] (A : Matrix ι κ ℝ) (h : LinearIndependent ℝ A.row) :
    IsUnit (A*Aᵀ).det := by
  rw [← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  intro x y e
  have t : (A*Aᵀ) *ᵥ (x-y) = 0 := by rw [mulVec_sub,e,sub_self]
  rw [← mulVec_mulVec,mulVec_transpose] at t
  have eq := congrArg (fun z => (x-y) ⬝ᵥ z) t
  simp only [dotProduct_mulVec,dotProduct_zero,dotProduct_self_eq_zero] at eq
  exact sub_eq_zero.mp ((vecMul_injective_iff.mpr h) (eq.trans (zero_vecMul A).symm))

def real (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (Int.castRingHom ℝ)

lemma det_ge [DecidableEq ι] (A : Matrix ι κ ℤ)
    (u : IsUnit (real A * (real A)ᵀ).det) : 1 ≤ |(real A * (real A)ᵀ).det| := by
  have e : ((A*Aᵀ).det : ℝ) = (real A * (real A)ᵀ).det := by
    have t := (Int.castRingHom ℝ).map_det (A*Aᵀ)
    rw [RingHom.mapMatrix_apply,Matrix.map_mul] at t
    exact t
  have nz : (A*Aᵀ).det ≠ 0 := by
    intro h
    apply u.ne_zero
    rw [← e,h,Int.cast_zero]
  rw [← e]
  exact_mod_cast Int.one_le_abs nz

lemma det_bound [DecidableEq ι] {A : Matrix ι ι ℝ} (m : Fintype.card ι ≤ S)
    (h : ∀ i j, |A i j| ≤ (S:ℝ)^3) :
    |A.det| ≤ (S:ℝ)^(4*Fintype.card ι) := by
  have t : |A.det| ≤ (Fintype.card ι).factorial • ((S:ℝ)^3)^Fintype.card ι :=
    Matrix.det_le (abv:=AbsoluteValue.abs) h
  rw [nsmul_eq_mul] at t
  apply t.trans
  rw [pow_mul,show (S:ℝ)^4 = S * (S:ℝ)^3 by ring,mul_pow]
  gcongr
  exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left m _)

def stepBound (m S : ℕ) := S^(4*m+2)

/-- Solve a consistent unit correction on independent rows without enlarging
    the exponent with the bit magnitude of the entries. -/
lemma correction (A : Matrix ι κ ℤ) (h : LinearIndependent ℝ (real A).row)
    (one : 1 ≤ S) (m : Fintype.card ι ≤ S) (n : Fintype.card κ ≤ S)
    (b : ∀ i j, |real A i j| ≤ S) (r : ι → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    ∃ z, real A *ᵥ z = r ∧ ∀ j, |z j| ≤ (stepBound (Fintype.card ι) S : ℝ) := by
  classical
  let B := real A
  let G := B * Bᵀ
  have u : IsUnit G.det := gram_unit B h
  have hi : (1:ℝ) ≤ S := by exact_mod_cast one
  have bound (i j : ι) : |G i j| ≤ (S:ℝ)^3 := by
    have hn : (Fintype.card κ:ℝ) ≤ S := by exact_mod_cast n
    apply (dot_bound (x:=B i) (y:=B j) (b i) (b j)).trans
    rw [show (S:ℝ)^3 = S*(S*S:ℝ) by ring]
    gcongr
  let v := G⁻¹ *ᵥ r
  have small (i : ι) : |v i| ≤ (S:ℝ)^(4*Fintype.card ι) := by
    have e : G.det * v i = (G.updateCol i r).det := by
      have t := congrFun (G.det_smul_inv_mulVec_eq_cramer r u) i
      rw [cramer_apply] at t
      exact t
    calc
      _ ≤ |G.det| * |v i| := le_mul_of_one_le_left (abs_nonneg _) (det_ge A u)
      _ = |(G.updateCol i r).det| := by rw [← abs_mul,e]
      _ ≤ _ := det_bound m (fun j k => by
        rw [updateCol_apply]; split
        · exact (hr j).trans (one_le_pow₀ hi)
        exact bound j k)
  refine ⟨Bᵀ *ᵥ v,?_,fun j => ?_⟩
  · change B *ᵥ Bᵀ *ᵥ G⁻¹ *ᵥ r = _
    rw [mulVec_mulVec]
    change G *ᵥ G⁻¹ *ᵥ r = _
    rw [mulVec_mulVec,mul_nonsing_inv _ u,one_mulVec]
  have hm : (Fintype.card ι:ℝ) ≤ S := by exact_mod_cast m
  apply (dot_bound (x:=Bᵀ j) (fun i => b i j) small).trans
  rw [stepBound,Nat.cast_pow,pow_add]
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  exact le_of_eq (by ring)

end Hull.Hoffman
#print axioms Hull.Hoffman.correction
