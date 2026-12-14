import Expansion
import BatchRows
open Set
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Hull.Tensor

variable {n L : ℕ} {p : Fin n → Block}

lemma expand_row (hp : Ordered p L) (hl : 3 ≤ L) (j : Fin n) (i : (p j).R) :
    ∃ e : Expansion p L, e.eval = (p j).u i ∧ e.c j = (p j).c i ∧ e.stops (j.val+1) := by
  obtain ⟨e,he,hz⟩ := expand_complex (hp j i)
  let f := Function.update e.c j ((p j).c i)
  have eq : f j = (p j).c i := Function.update_self _ _ _
  have ne (k : Fin n) (h : k ≠ j) : f k = e.c k := Function.update_of_ne h _ _
  have rat (k : Fin n) (a : (p k).D) : Box L (f k a) := by
    by_cases h : k = j
    · subst k; rw [eq]; exact ((p j).bounded _ _).mono hl
    rw [ne k h]; exact e.qc _ _
  refine ⟨⟨e.a,f,e.qa,rat⟩,?_,eq,?_⟩
  · let d := ∑ a, (p j).c i a * (p j).y a
    have h (k : Fin n) : (∑ a, f k a * (p k).y a) =
        (∑ a, e.c k a * (p k).y a) + if k = j then d else 0 := by
      by_cases hk : k = j
      · subst k; simp [eq,hz j le_rfl,d]
      simp [ne k hk,hk]
    simp only [Expansion.eval,h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,← add_assoc]
    exact (congrArg (· + d) he).trans (sub_add_cancel _ _)
  · intro k hk a
    change f k a = 0
    rw [ne k (by omega),hz k (by omega)]

variable {D : Type} [Fintype D]

def transpose (c : D → ℂ) : ℂ →ₗ[ℝ] EuclideanSpace ℝ D where
  toFun := normal c
  map_add' := by
    intros; apply PiLp.ext; intro i; simp [normal,add_mul]
  map_smul' := by
    intros; apply PiLp.ext; intro i; simp [normal,Complex.mul_re]; ring

lemma transpose_inner (c : D → ℂ) (y : D → ℝ) (x : ℂ) :
    ⟪WithLp.toLp 2 y,transpose c x⟫ = ⟪∑ i, c i * y i,x⟫ := by
  rw [sum_inner,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [transpose,normal,Complex.mul_re,Complex.mul_im]
  ring

def forms {ι : Type} (e : ι → Expansion p L) :
    Calibration.Forms ι (fun j => EuclideanSpace ℝ (p j).D) where
  a i := (e i).a
  B j i := transpose ((e i).c j)

lemma intended {ι : Type} [Fintype ι] {e : ι → Expansion p L} {u : ι → ℂ}
    (he : ∀ i, (e i).eval = u i) (hu : ∀ i, ‖u i‖ = 1) : (forms e).Intended u := by
  refine ⟨hu,fun j => WithLp.toLp 2 (p j).y,fun i x => ?_⟩
  simp only [← he,Expansion.eval,inner_add_left,sum_inner,forms,transpose_inner]

end Hull.Tensor
#print axioms Hull.Tensor.intended
