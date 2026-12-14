import Hull
open Polynomial
noncomputable section
namespace Hull.Gap

/-- Submultiplicative size used recursively for the two elimination variables. -/
structure Mass (R : Type) [CommRing R] where
  val : R → ℕ
  zero : val 0 = 0
  one : val 1 = 1
  neg : ∀ x, val (-x) = val x
  add : ∀ x y, val (x+y) ≤ val x + val y
  mul : ∀ x y, val (x*y) ≤ val x * val y

namespace Mass
variable {R ι : Type} [CommRing R] (m : Mass R)

lemma sum (s : Finset ι) (f : ι → R) : m.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, m.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m.zero]
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (m.add ..).trans (Nat.add_le_add_left ih _)

lemma prod (s : Finset ι) (f : ι → R) : m.val (∏ i ∈ s, f i) ≤ ∏ i ∈ s, m.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m.one]
  | insert i s h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h]
    exact (m.mul ..).trans (Nat.mul_le_mul_left _ ih)

lemma pow (x : R) (n : ℕ) : m.val (x^n) ≤ m.val x ^ n := by
  simpa using m.prod (Finset.range n) (fun _ => x)

lemma det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) {K : ℕ}
    (h : ∀ i j, m.val (M i j) ≤ K) :
    m.val M.det ≤ (Fintype.card ι).factorial * K ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  apply (m.sum _ _).trans
  have sign (u : ℤˣ) : m.val (u.val : R) = 1 := by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp [m.neg,m.one]
  have t (σ : Equiv.Perm ι) :
      m.val ((↑(Equiv.Perm.sign σ).val : R) * ∏ i, M (σ i) i) ≤ K ^ Fintype.card ι := by
    apply (m.mul ..).trans
    rw [sign,one_mul]
    apply (m.prod _ _).trans
    simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun i _ => h (σ i) i)
  simpa [Fintype.card_perm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => t i)

def size (p : R[X]) := p.sum fun _ a => m.val a

lemma size_add (p q : R[X]) : m.size (p+q) ≤ m.size p + m.size q := by
  unfold size
  rw [sum_eq_of_subset _ (fun _ => m.zero) support_add,
      sum_eq_of_subset (p:=p) _ (fun _ => m.zero) (Finset.subset_union_left (s₂:=q.support)),
      sum_eq_of_subset (p:=q) _ (fun _ => m.zero) (Finset.subset_union_right (s₁:=p.support)),
      ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact m.add ..

lemma size_sum (s : Finset ι) (f : ι → R[X]) :
    m.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, m.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (m.size_add ..).trans (Nat.add_le_add_left ih _)

lemma size_mul (p q : R[X]) : m.size (p*q) ≤ m.size p * m.size q := by
  conv => lhs; rw [← sum_monomial_eq p,← sum_monomial_eq q]
  simp only [size,sum_def,Finset.sum_mul,Finset.mul_sum]
  apply le_trans (m.size_sum _ _)
  refine Finset.sum_le_sum fun i _ => (m.size_sum _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [monomial_mul_monomial,size,sum_monomial_index _ _ m.zero]
  exact m.mul ..

def poly : Mass R[X] where
  val := m.size
  zero := by simp [size]
  one := by rw [← map_one (C : R →+* R[X]),size,sum_C_index m.zero,m.one]
  neg p := by simp [size,sum_def,m.neg]
  add := m.size_add
  mul := m.size_mul

lemma coeff (p : R[X]) (i : ℕ) : m.val (p.coeff i) ≤ m.poly.val p := by
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (f:=fun j => m.val (p.coeff j)) (fun _ _ => Nat.zero_le _) h
  simp [notMem_support_iff.mp h,m.zero]

lemma C_val (x : R) : m.poly.val (C x) = m.val x := sum_C_index m.zero
lemma X_val : m.poly.val X = 1 := (sum_X_index (f:=fun _ x => m.val x) m.zero).trans m.one

def integer : Mass ℤ :=
  ⟨Int.natAbs,rfl,rfl,Int.natAbs_neg,Int.natAbs_add_le,fun _ _ => (Int.natAbs_mul ..).le⟩

end Mass
end Hull.Gap
#print axioms Hull.Gap.Mass.poly
#print axioms Hull.Gap.Mass.det
