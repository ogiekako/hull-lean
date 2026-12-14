import Penalty
open Matrix
noncomputable section
namespace Hull.Hoffman

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℕ}
  {A : Matrix ι (Option κ) ℤ} {f : (κ → ℝ) → ℝ} {L T K U : ℝ}

def extra (r a : ℝ) := |r| + |a+r| - a

lemma extra_pos (r a : ℝ) : 0 ≤ extra r a := by
  unfold extra
  linarith [neg_le_abs r,le_abs_self (a+r)]

lemma extra_le (r a : ℝ) : r ≤ extra r a := by
  unfold extra
  linarith [abs_nonneg r,le_abs_self (a+r)]

lemma extra_zero {r a : ℝ} (lo : -a ≤ r) (hi : r ≤ 0) : extra r a = 0 := by
  rw [extra,abs_of_nonpos hi,abs_of_nonneg (by linarith : 0 ≤ a+r)]
  ring

def chargePairs (r : ι → ℝ) (a : ℝ) := ∑ i, (|r i| + |a+r i|)

lemma total (r : ι → ℝ) (a : ℝ) :
    chargePairs r a = Fintype.card ι * a + ∑ i, extra (r i) a := by
  simp [extra,Finset.sum_sub_distrib,chargePairs]

lemma minimum (r : ι → ℝ) (a : ℝ) (h : ∀ i, -a ≤ r i ∧ r i ≤ 0) :
    chargePairs r a = Fintype.card ι * a := by
  rw [total,Finset.sum_eq_zero (fun i _ => extra_zero (h i).1 (h i).2),add_zero]

def affine (A : Matrix ι (Option κ) ℤ) (x : κ → ℝ) (i : ι) := real A i ⬝ᵥ liftOne x

def paired (A : Matrix ι (Option κ) ℤ) (f : (κ → ℝ) → ℝ) (K U P : ℝ) (x : κ → ℝ) :=
  f x + chargePairs (fun j => x j - K) (2*K) + P * chargePairs (affine A x) U

def limit (m n : ℕ) (T K U P : ℝ) := T + n * (2*K) + P * (m * U)

theorem pairs_iff (b : Bounds A S) (c : Cost f L) (ht : 0 ≤ T)
    (box : ∀ x, (∀ i, affine A x i ≤ 0) →
      (∀ j, |x j| ≤ K) ∧ (∀ i, -U ≤ affine A x i)) :
    (∃ x, (∀ i, affine A x i ≤ 0) ∧ f x ≤ T) ↔
    let m := Fintype.card ι
    let n := Fintype.card κ
    let P := weight m n S L T
    ∃ x, paired A f K U P x ≤ limit m n T K U P := by
  constructor
  · rintro ⟨x,h,hf⟩
    obtain ⟨bound,low⟩ := box x h
    refine ⟨x,?_⟩
    rw [paired,limit,minimum _ _ (fun j => by
      obtain ⟨a,d⟩ := abs_le.mp (bound j)
      constructor <;> linarith),minimum _ _ (fun i => ⟨low i,h i⟩)]
    gcongr
  rintro ⟨x,h⟩
  apply (exact_penalty b c ht).mpr
  let ε := ∑ i, extra (affine A x i) U
  refine ⟨x,ε,Finset.sum_nonneg (fun i _ => extra_pos _ _),fun i => ?_,?_⟩
  · exact (extra_le (affine A x i) U).trans
      (Finset.single_le_sum (f:=fun j => extra (affine A x j) U)
        (fun j _ => extra_pos _ _) (Finset.mem_univ i))
  rw [paired,limit,total,total] at h
  have a : 0 ≤ ∑ j, extra (x j - K) (2*K) := Finset.sum_nonneg fun j _ => extra_pos _ _
  unfold ε
  linarith only [h,a]

end Hull.Hoffman
#print axioms Hull.Hoffman.pairs_iff
