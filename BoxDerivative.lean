import BoxForm
open scoped Classical
open Finset Function
noncomputable section
namespace Hull.Gap

variable {ι : Type} [Fintype ι] {f : Point ι → ℝ} {d b : ℕ}

lemma mon_derivative (a : Power ι) (x : Point ι) (i : ι) :
    HasDerivAt (fun t => mon a (update x i t))
      ((a i:ℝ) * mon (a - spike i 1) x) (x i) := by
  let w := ∏ j ∈ univ.erase i, x j ^ a j
  have e : (fun t => mon a (update x i t)) = fun t => w * t ^ a i := by
    funext t
    rw [mon,← prod_erase_mul _ _ (mem_univ i),update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  have g : mon (a - spike i 1) x = w * x i ^ (a i-1) := by
    rw [mon,← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    · exact prod_congr rfl fun j hj => by simp [spike,(mem_erase.mp hj).1]
    simp [spike]
  rw [e,g,mul_left_comm]
  exact (hasDerivAt_pow _ _).const_mul _

lemma Form.zero : Form (ι:=ι) d b (fun _ => 0) := by
  apply (Form.term (0 : Power ι) 0 (by simp [deg]) (by simp)).changeFun
  simp

lemma Form.derivative (hf : Form d b f) (i : ι) :
    ∃ g, Form (d-1) (d*b) g ∧ ∀ x, HasDerivAt (fun t => f (update x i t)) (g x) (x i) := by
  induction hf with
  | @term a z b hd hz =>
    by_cases e : a i = 0
    · refine ⟨_,Form.zero,fun x => ?_⟩
      simpa [e] using (mon_derivative a x i).const_mul (z:ℝ)
    have u := congrArg deg (remove a i 1 (by omega))
    rw [deg_add,deg_spike] at u
    have le := (deg_ge a i).trans hd
    have bound : ((a i:ℤ)*z).natAbs ≤ d*b := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul le hz
    refine ⟨_,Form.term (a - spike i 1) _ (by omega) bound,fun x => ?_⟩
    rw [Int.cast_mul,Int.cast_natCast,mul_comm (a i:ℝ),mul_assoc]
    exact (mon_derivative a x i).const_mul _
  | add _ _ h ih jh =>
    obtain ⟨g,hg,u⟩ := ih
    obtain ⟨k,hk,v⟩ := jh
    exact ⟨_,Form.add hg hk (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h),
      fun x => (u x).add (v x)⟩

def perturb (u : ℝ) (f : Point ι → ℝ) (x : Point ι) :=
  f x + (u/6) * ∑ j, x j ^ 6

lemma perturb_deriv {g : Point ι → ℝ} (x : Point ι) (i : ι) (u : ℝ)
    (h : HasDerivAt (fun t => f (update x i t)) (g x) (x i)) :
    HasDerivAt (fun t => perturb u f (update x i t)) (g x + u * x i ^ 5) (x i) := by
  let w := ∑ j ∈ univ.erase i, x j ^ 6
  have e (t : ℝ) : (∑ j, (update x i t j)^6) = w + t^6 := by
    rw [← sum_erase_add _ _ (mem_univ i),update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp only [perturb,e]
  rw [show u * x i ^ 5 = u/6 * ((6:ℕ) * x i ^ (6-1:ℕ)) by norm_num; ring]
  exact h.add (((hasDerivAt_pow 6 (x i)).const_add w).const_mul (u/6))

end Hull.Gap
#print axioms Hull.Gap.Form.derivative
