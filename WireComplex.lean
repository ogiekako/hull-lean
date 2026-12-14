import WireBits
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Wire

structure PairCost (S : Set ℝ) (n : ℕ) (x : ℂ) : Prop where
  re : Cost S n x.re
  im : Cost S n x.im

def parts (z : ℂ) : Set ℝ := {z.re,z.im}
def values {ι : Type} (z : ι → ℂ) := ⋃ i, parts (z i)

namespace PairCost
variable {S T : Set ℝ} {m n : ℕ} {x y : ℂ} {ι : Type} [Fintype ι]

lemma mono (a : PairCost S n x) (h : n ≤ m) : PairCost S m x :=
  ⟨a.re.mono h,a.im.mono h⟩
lemma extend (a : PairCost S n x) (h : S ⊆ T) : PairCost T n x :=
  ⟨a.re.extend h,a.im.extend h⟩

omit [Fintype ι] in
lemma free {v : ι → ℂ} (h : values v ⊆ S) (j : ι) : PairCost S 0 (v j) := by
  have t := (Set.subset_iUnion (fun i => parts (v i)) j).trans h
  exact ⟨Cost.free (t (by simp [parts])),Cost.free (t (by simp [parts]))⟩

lemma family {v : ι → ℂ} (a : ∀ i, PairCost S n (v i)) :
    Builds S (Fintype.card ι * (n+n)) (values v) := by
  apply Builds.family
  intro i
  apply (Builds.union (a i).re (a i).im).mono le_rfl
  intro x; simp [parts,or_comm]

lemma add (a : PairCost S n x) (b : PairCost S m y) : PairCost S (n+m+1) (x+y) :=
  ⟨a.re.add b.re,a.im.add b.im⟩
lemma sub (a : PairCost S n x) (b : PairCost S m y) : PairCost S (n+m+1) (x-y) :=
  ⟨a.re.sub b.re,a.im.sub b.im⟩
lemma mul (a : PairCost S n x) (b : PairCost S m y) :
    PairCost S (n+m+1+(n+m+1)+1) (x*y) :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im),(a.re.mul b.im).add (a.im.mul b.re)⟩

lemma smul {r : ℝ} (a : Cost S n r) (b : PairCost S m x) : PairCost S (n+m+1) (r • x) := by
  constructor
  · rw [Complex.smul_re,smul_eq_mul]; exact a.mul b.re
  · rw [Complex.smul_im,smul_eq_mul]; exact a.mul b.im

lemma dot (a : PairCost S n x) (b : PairCost S m y) :
    Cost S (n+m+1+(n+m+1)+1) ⟪x,y⟫ := by
  have eq : ⟪x,y⟫ = x.re*y.re+x.im*y.im := by
    have h := norm_add_sq_real x y
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im] at h
    linarith
  rw [eq]
  exact (a.re.mul b.re).add (a.im.mul b.im)

lemma norm_sq (a : PairCost S n x) : Cost S (n+1+(n+1)+1) (‖x‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← pow_two,← pow_two]
  exact a.re.sq.add a.im.sq

lemma sum {v : ι → ℂ} (a : ∀ i, PairCost S n (v i)) :
    PairCost S (1+Fintype.card ι*(n+1)) (∑ i, v i) := by
  constructor
  · rw [Complex.re_sum]; exact Cost.sum fun i => (a i).re
  · rw [Complex.im_sum]; exact Cost.sum fun i => (a i).im

end PairCost
end Hull.Wire
#print axioms Hull.Wire.PairCost.dot
