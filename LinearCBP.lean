import IntegerGraph
open ConnLean Matrix
noncomputable section
namespace Hull.Hoffman

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ] {q S T : ℕ}
  {A : Matrix ι (Option κ) ℤ} {B : α → κ → GaussianInt}

def multiplier (m n a S T : ℕ) := (a*n*S + T + 1) * factor m (n+1) S
def cap (m n S T p : ℕ) := 2 * (T + n * (2*S) + p * (m * S^3))

def produce (A : Matrix ι (Option κ) ℤ) (B : α → κ → GaussianInt)
    (S T : ℕ) (e : Fin q ≃ Address α ι κ) : IntCBP :=
  let m := Fintype.card ι
  let n := Fintype.card κ
  let p := multiplier m n (Fintype.card α) S T
  ⟨q,q,fun i j => cell A B p (e i) (e j),fun i => right A S (S^3) p (e i),cap m n S T p⟩

lemma indexed (e : Fin q ≃ Address α ι κ) (M : Address α ι κ → Address α ι κ → GaussianInt)
    (r : Address α ι κ → GaussianInt) (C : ℕ) :
    (IntCBP.mk q q (fun i j => M (e i) (e j)) (fun i => r (e i)) C).yes ↔
    ∃ v : Address α ι κ → ℂ, (∀ i, ∑ j, (M i j).toComplex * v j = (r i).toComplex) ∧
      (∑ j, ‖v j‖) ≤ (C:ℝ) := by
  simp only [IntCBP.yes]
  constructor
  · rintro ⟨v,h,hv⟩
    refine ⟨fun j => v (e.symm j),fun i => ?_,?_⟩
    · obtain ⟨k,rfl⟩ := e.surjective i
      rw [← Equiv.sum_comp e]
      simpa only [Equiv.symm_apply_apply] using h k
    rw [← Equiv.sum_comp e]
    simpa only [Equiv.symm_apply_apply] using hv
  rintro ⟨v,h,hv⟩
  refine ⟨fun j => v (e j),fun i => ?_,?_⟩
  · have u := h (e i)
    rw [← Equiv.sum_comp e] at u
    exact u
  exact (Equiv.sum_comp e (fun j => ‖v j‖)).trans_le hv

lemma slack_bound (b : Bounds A S) {x : κ → ℝ} (hx : ∀ j, |x j| ≤ S) (i : ι) :
    -(S:ℝ)^3 ≤ affine A x i := by
  have h (j : Option κ) : |liftOne x j| ≤ S := by
    cases j with
    | none => simp only [liftOne,abs_one]; exact_mod_cast b.one
    | some j => exact hx j
  apply (abs_le.mp ?_).1
  apply (dot_bound (x:=real A i) (b.entry i) h).trans
  rw [show (S:ℝ)^3 = S*(S*S:ℝ) by ring]
  gcongr
  exact_mod_cast b.cols

theorem produce_iff (b : Bounds A S) (c : ∀ i j, ‖embed B i j‖ ≤ S)
    (box : ∀ x, (∀ i, affine A x i ≤ 0) → ∀ j, |x j| ≤ S)
    (e : Fin q ≃ Address α ι κ) :
    (produce A B S T e).yes ↔
      ∃ x, (∀ i, affine A x i ≤ 0) ∧ price (embed B) x ≤ T := by
  let p := multiplier (Fintype.card ι) (Fintype.card κ) (Fintype.card α) S T
  have h := linear_to_complex b (price_cost (by positivity) c)
    (show (0:ℝ) ≤ T by positivity) (fun x hx => ⟨box x hx,slack_bound b (box x hx)⟩)
  rw [h]
  unfold produce
  dsimp only
  rw [indexed e (cell A B p) (right A S (S^3) p)]
  simp only [cell_spec A B S (S^3) p,right_spec A B S (S^3) p]
  simp only [cap,limit,p,multiplier,weight,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

end Hull.Hoffman
#print axioms Hull.Hoffman.produce_iff
