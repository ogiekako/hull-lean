import ConnLean.Defs

open ConnLean
open scoped ComplexConjugate
noncomputable section
namespace Hull

variable {ι κ : Type} [Fintype ι]

def charge (z : ι → ℂ) := ∑ i, ‖z i‖

/-- Real-linear equations written as P z + R conj(z) = b. -/
structure RealSystem (ι κ : Type) where
  P : κ → ι → GaussianRat
  R : κ → ι → GaussianRat
  b : κ → GaussianRat
  T : ℚ

structure CBP (ι κ : Type) where
  A : κ → ι → GaussianRat
  b : κ → GaussianRat
  T : ℚ

def CBP.feasible (S : CBP ι κ) :=
  ∃ z : ι → ℂ, (∀ k, ∑ i, (S.A k i).toComplex * z i = (S.b k).toComplex) ∧
    charge z ≤ S.T

namespace RealSystem

variable (S : RealSystem ι κ)

def row (k : κ) (u w : ι → ℂ) :=
  ∑ i, ((S.P k i).toComplex * u i + (S.R k i).toComplex * w i)

def feasible :=
  ∃ z : ι → ℂ, (∀ k, S.row k z (fun i => conj (z i)) = (S.b k).toComplex) ∧
    charge z ≤ S.T

def doubleSystem : CBP (ι ⊕ ι) (κ ⊕ κ) where
  A := Sum.elim (fun k => Sum.elim (S.P k) (S.R k))
    (fun k => Sum.elim (fun i => (S.R k i).conj) (fun i => (S.P k i).conj))
  b := Sum.elim S.b (fun k => (S.b k).conj)
  T := 2 * S.T

lemma double_iff : S.doubleSystem.feasible ↔
    ∃ u w : ι → ℂ, (∀ k, S.row k u w = (S.b k).toComplex) ∧
      (∀ k, S.row k (fun i => conj (w i)) (fun i => conj (u i)) = (S.b k).toComplex) ∧
      charge u + charge w ≤ 2 * (S.T : ℝ) := by
  have rows (z : ι ⊕ ι → ℂ) :
      (∀ k, ∑ i, (S.doubleSystem.A k i).toComplex * z i = (S.doubleSystem.b k).toComplex) ↔
      (∀ k, S.row k (fun i => z (.inl i)) (fun i => z (.inr i)) = (S.b k).toComplex) ∧
      (∀ k, S.row k (fun i => conj (z (.inr i))) (fun i => conj (z (.inl i))) =
        (S.b k).toComplex) := by
    rw [Sum.forall]
    simp only [doubleSystem, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, row,
      Finset.sum_add_distrib, GaussianRat.toComplex_conj]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro k
    rw [← (starRingEnd ℂ).injective.eq_iff]
    simp only [map_add, map_sum, map_mul, starRingEnd_self_apply]
    rw [add_comm]
  unfold CBP.feasible
  simp only [rows]
  simp only [charge, Fintype.sum_sum_type, doubleSystem, Rat.cast_mul,
    Rat.cast_ofNat, and_assoc]
  constructor
  · rintro ⟨z, h⟩
    exact ⟨fun i => z (.inl i), fun i => z (.inr i), h⟩
  · rintro ⟨u, w, h⟩
    exact ⟨Sum.elim u w, h⟩

theorem double_correct : S.doubleSystem.feasible ↔ S.feasible := by
  rw [double_iff]
  constructor
  · rintro ⟨u, w, h, g, l⟩
    refine ⟨fun i => (u i + conj (w i)) / 2, fun k => ?_, ?_⟩
    · calc
        _ = (S.row k u w + S.row k (fun i => conj (w i)) (fun i => conj (u i))) / 2 := by
          unfold row
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_div₀, map_add, map_ofNat, starRingEnd_self_apply]
          ring
        _ = _ := by rw [h, g]; ring
    · unfold charge at *
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => norm_add_le (u i) (conj (w i)))
      simp only [Finset.sum_add_distrib, Complex.norm_conj] at hle
      simp only [norm_div, Complex.norm_ofNat, ← Finset.sum_div]
      linarith
  · rintro ⟨z, h, l⟩
    exact ⟨z, fun i => conj (z i), h, by simpa using h,
      by simp [charge, two_mul] at l ⊢; exact add_le_add l l⟩

end RealSystem
end Hull
#print axioms Hull.RealSystem.double_correct
