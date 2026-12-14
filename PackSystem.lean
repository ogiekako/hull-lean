import IntegerSystem
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.Tensor
open Calibration

variable {R I : Type} [Fintype R] [Fintype I]

def integral (x : ℂ) : GaussianInt := ⟨⌊x.re⌋,⌊x.im⌋⟩

lemma integral_exact {x : ℂ} {k : ℕ}
    (h : ∃ g : GaussianInt, g.toComplex = x ∧ Short k g) :
    (integral x).toComplex = x ∧ Short k (integral x) := by
  obtain ⟨g,rfl,u⟩ := h
  have e : integral g.toComplex = g := by ext <;> simp [integral]
  rw [e]; exact ⟨rfl,u⟩

def packWith {r s : ℕ} (f : Fin r ≃ R) (g : Fin s ≃ I)
    (M : R → I → ℂ) (b : R → ℂ) (T L : ℕ) : IntCBP where
  rows := r
  cols := s
  mat r i := integral (M (f r) (g i) * factor L)
  rhs r := integral (b (f r) * factor L)
  cap := T

omit [Fintype R] in
theorem packWith_spec {r s : ℕ} (f : Fin r ≃ R) (g : Fin s ≃ I)
    (M : R → I → ℂ) (b : R → ℂ) (T L k : ℕ)
    (hm : ∀ r i, Box L (M r i))
    (hb : ∀ r, ∃ g : GaussianInt, g.toComplex = b r * factor L ∧ Short k g)
    (ht : T ≤ 2^k) (hl : 381*L ≤ k) :
    (packWith f g M b T L).short k ∧
    ((packWith f g M b T L).yes ↔
      ∃ v : I → ℂ, (∀ r, ∑ i, M r i * v i = b r) ∧ (∑ i, ‖v i‖) ≤ (T:ℝ)) := by
  let P := packWith f g M b T L
  have em (r : Fin P.rows) (i : Fin P.cols) := integral_exact (hm (f r) (g i)).clear
  have eb (r : Fin P.rows) := integral_exact (hb (f r))
  refine ⟨⟨fun r i => (em r i).2.mono hl,fun r => (eb r).2,ht⟩,?_⟩
  have row (v : I → ℂ) (r : Fin P.rows) :
      (∑ i, (P.mat r i).toComplex * v (g i) = (P.rhs r).toComplex) ↔
      ∑ i, M (f r) i * v i = b (f r) := by
    have sum : (∑ i, (P.mat r i).toComplex * v (g i)) =
        (∑ i, M (f r) i * v i)*factor L := by
      rw [Finset.sum_mul,← Equiv.sum_comp g]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show (P.mat r i).toComplex = _ from (em r i).1]; ring
    rw [sum,show (P.rhs r).toComplex = _ from (eb r).1,mul_left_inj' (factor_ne L)]
  constructor
  · rintro ⟨w,hw,c⟩
    let v := fun i => w (g.symm i)
    refine ⟨v,?_,?_⟩
    · intro t
      obtain ⟨r,rfl⟩ := f.surjective t
      apply (row v r).mp
      simpa only [v,Equiv.symm_apply_apply] using hw r
    · rw [← Equiv.sum_comp g]; simp only [v,Equiv.symm_apply_apply]; exact c
  · rintro ⟨v,hv,c⟩
    refine ⟨fun i => v (g i),fun r => (row v r).mpr (hv _),?_⟩
    exact (Equiv.sum_comp g (fun i => ‖v i‖)).trans_le c

abbrev pack := @packWith R I (Fintype.card R) (Fintype.card I)
  (Fintype.equivFin R).symm (Fintype.equivFin I).symm

theorem pack_spec (M : R → I → ℂ) (b : R → ℂ) (T L k : ℕ)
    (hm : ∀ r i, Box L (M r i))
    (hb : ∀ r, ∃ g : GaussianInt, g.toComplex = b r * factor L ∧ Short k g)
    (ht : T ≤ 2^k) (hl : 381*L ≤ k) :
    (pack M b T L).short k ∧
    ((pack M b T L).yes ↔
      ∃ v : I → ℂ, (∀ r, ∑ i, M r i * v i = b r) ∧ (∑ i, ‖v i‖) ≤ (T:ℝ)) := by
  exact packWith_spec (Fintype.equivFin R).symm (Fintype.equivFin I).symm M b T L k hm hb ht hl

end Hull.Tensor
#print axioms Hull.Tensor.pack_spec
