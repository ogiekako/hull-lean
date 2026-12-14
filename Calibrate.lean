import Balance

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Calibration

variable {ι : Type} [Fintype ι] {n : ℕ} {E : Fin n → Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]

/-- B j i is the transpose of the coefficient of parameter j in affine form i. -/
structure Forms (ι : Type) {n : ℕ} (E : Fin n → Type)
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)] where
  a : ι → ℂ
  B : ∀ j, ι → (ℂ →ₗ[ℝ] E j)

namespace Forms
variable (F : Forms ι E) {u : ι → ℂ}

def Intended (u : ι → ℂ) :=
  (∀ i, ‖u i‖ = 1) ∧ ∃ y : ∀ j, E j,
    ∀ i z, ⟪u i,z⟫ = ⟪F.a i,z⟫ + ∑ j, ⟪y j,F.B j i z⟫

def Balanced (z : ι → ℂ) := ∀ j, ∑ i, F.B j i (z i) = 0

def Accepts (C : ℝ) (z : ι → ℂ) :=
  F.Balanced z ∧ ∑ i, ⟪F.a i,z i⟫ = C ∧ charge z ≤ C

lemma scalar (hu : F.Intended u) {z : ι → ℂ} (h : F.Balanced z) :
    ∑ i, ⟪u i,z i⟫ = ∑ i, ⟪F.a i,z i⟫ := by
  obtain ⟨y,eq⟩ := hu.2
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_comm (f := fun i j => ⟪y j,F.B j i (z i)⟫)]
  simp only [← inner_sum,h _,inner_zero_right,Finset.sum_const_zero,add_zero]

theorem sound (hu : F.Intended u) {C : ℝ} {z : ι → ℂ} (h : F.Accepts C z) :
    charge z = C ∧ ∀ i, z i = ‖z i‖ • u i :=
  alignment hu.1 ((F.scalar hu h.1).trans h.2.1) h.2.2

theorem extend (hu : F.Intended u) {out : Set ι} {groups : Fin n → Set ι} {M η C : ℝ}
    (ctrl : Control (fun j i => F.B j i (u i)) groups out M η) (hm : 0 ≤ M)
    (spare : ι) (free : spare ∉ out) (hs : ∀ j, F.B j spare = 0)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (cap : (∑ i, a i)*(1+M/η)^n ≤ C) :
    ∃ z, F.Accepts C z ∧ ∀ i ∈ out, z i = a i • u i := by
  obtain ⟨b,hb,fix,zero,total⟩ := ctrl.complete hm a ha spare free (by simp [hs]) cap
  let z (i) := b i • u i
  have bal : F.Balanced z := by
    intro j
    simp only [z,map_smul]
    exact zero j
  have eq : charge z = C := by
    unfold charge
    simp only [z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb _),hu.1,mul_one,total]
  refine ⟨z,⟨bal,?_,eq.le⟩,fun i hi => by simp [z,fix i hi]⟩
  rw [← F.scalar hu bal]
  simp only [z,real_inner_smul_right,real_inner_self_eq_norm_sq,hu.1,one_pow,mul_one,total]

end Forms
end Hull.Calibration
#print axioms Hull.Calibration.Forms.sound
#print axioms Hull.Calibration.Forms.extend
