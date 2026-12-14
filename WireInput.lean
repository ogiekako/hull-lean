import WireRun
open ConnLean
noncomputable section
namespace Hull.IntCBP
open Newton Wire

lemma int_cost {x : ℤ} {b : ℕ} (h : x.natAbs ≤ 2^b) :
    Wire.Cost ∅ (3+3*b) (x:ℝ) := by
  have a := Wire.Cost.nat (S:=∅) h
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at a
  rcases le_total 0 (x:ℝ) with e|e
  · rw [abs_of_nonneg e] at a
    exact a.mono (by omega)
  rw [abs_of_nonpos e] at a
  have t := Wire.Cost.zero.sub a
  rw [sub_neg_eq_add,zero_add] at t
  exact t.mono (by omega)

lemma gaussian_cost {x : GaussianInt} {b : ℕ} (h : x.re.natAbs ≤ 2^b ∧ x.im.natAbs ≤ 2^b) :
    PairCost ∅ (3+3*b) x.toComplex := ⟨int_cost h.1,int_cost h.2⟩

def inputSize (r c N b : ℕ) :=
  r*(c*(3+3*N+(3+3*N))) + r*(3+3*N+(3+3*N)) + (24+5*b+5*N) + c*(16+10*b)

variable (p : IntCBP)
local notation "N" => p.code.length

theorem input_cost {b n : ℕ} (hp : precision N ≤ 2^b) (hn : n ≤ 2^b)
    {u : Fin p.cols → ℕ} (hu : ∀ j, u j ≤ 2*n) :
    ∃ S, Builds ∅ (inputSize p.rows p.cols N b) S ∧
      p.Available (smoothing N) (fun j => dyadic n (u j)/2) S := by
  have m := Builds.family fun i => PairCost.family fun j =>
    gaussian_cost (x:=p.mat i j) (p.mat_size i j)
  have r := PairCost.family fun i => gaussian_cost (x:=p.rhs i) (p.rhs_size i)
  have t := Wire.Cost.smoothing (S:=∅) hp
  have v (j) : Wire.Cost ∅ (16+10*b) (dyadic n (u j)/2) := by
    have a : u j ≤ 2^(b+1) := by rw [pow_succ']; exact (hu j).trans (Nat.mul_le_mul_left 2 hn)
    exact (((Wire.Cost.pow_two_bits a).div (Wire.Cost.pow_two_bits hn)).div
      Wire.Cost.two).mono (by omega)
  have c := (((m.union r).union t).union (Wire.Cost.family v))
  simp only [Fintype.card_fin] at c
  refine ⟨_,c,Or.inl (Or.inr rfl),Set.subset_union_right,fun i j => ?_,fun i => ?_⟩
  · apply PairCost.free (v:=fun j => (p.mat i j).toComplex) _ j
    exact (Set.subset_iUnion (fun i => values fun j => (p.mat i j).toComplex) i).trans
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
  apply PairCost.free (v:=fun i => (p.rhs i).toComplex) _ i
  exact Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)

end Hull.IntCBP
#print axioms Hull.IntCBP.input_cost
