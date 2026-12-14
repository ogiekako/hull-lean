import FinitePoints
import LinearCBP
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference
abbrev Axis (n : ℕ) := Fin n × Fin 2
variable {n : ℕ}

def point (x : Axis n → ℝ) (i : Fin n) := Plane.mk (x (i,0)) (x (i,1))

lemma at_axis (x : Axis n → ℝ) (j : Axis n) : point x j.1 j.2 = x j := by
  rcases j with ⟨i,k⟩
  fin_cases k <;> simp [point]

lemma surj_point (v : Fin n → Plane) : ∃ x, point x = v := by
  refine ⟨fun j => v j.1 j.2,?_⟩
  funext i
  ext k
  exact at_axis (fun j => v j.1 j.2) (i,k)

def pick (i : ℕ) (k : Fin 2) (j : Axis n) : ℤ :=
  if i = j.1.val ∧ k = j.2 then 1 else 0

lemma pick_sum (x : Axis n → ℝ) (i : ℕ) (k : Fin 2) :
    ∑ j, (pick i k j : ℝ) * x j = full (point x) i k := by
  by_cases h : i < n
  · let a : Axis n := (⟨i,h⟩,k)
    rw [Finset.sum_eq_single a]
    · simp only [full,dif_pos h]
      rw [show point x ⟨i,h⟩ k = x a from at_axis x a]
      simp [pick,a]
    · intro j _ hj
      have e : ¬ (i = j.1.val ∧ k = j.2) :=
        fun u => hj (Prod.ext (Fin.ext u.1.symm) u.2.symm)
      simp [pick,e]
    simp
  have e (j : Axis n) : i ≠ j.1.val := by omega
  simp [pick,e,full,h]

def diff (a : ℕ × ℕ) (k : Fin 2) (j : Axis n) := pick a.1 k j - pick a.2 k j

lemma diff_sum (x : Axis n → ℝ) (a : ℕ × ℕ) (k : Fin 2) :
    ∑ j, (diff a k j : ℝ) * x j = full (point x) a.1 k - full (point x) a.2 k := by
  simp only [diff,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,pick_sum]

def segment (a : ℕ × ℕ) (j : Axis n) : GaussianInt := ⟨diff a 0 j,diff a 1 j⟩
def edges (l : List (ℕ × ℕ)) (i : Fin l.length) (j : Axis n) := segment (l.get i) j

lemma segment_norm (x : Axis n → ℝ) (a : ℕ × ℕ) :
    ‖Hoffman.image (Hoffman.embed segment) x a‖ = price (full (point x)) a := by
  rw [Complex.norm_def,Complex.normSq_apply,price,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [Hoffman.image,Hoffman.embed,Complex.re_sum,Complex.im_sum,segment,Complex.mul_re,
    Complex.mul_im,diff_sum,Real.norm_eq_abs,pow_two]

lemma edges_price (x : Axis n → ℝ) (l : List (ℕ × ℕ)) :
    Hoffman.price (Hoffman.embed (edges l)) x = (l.map (price (full (point x)))).sum := by
  have e : l.map (price (full (point x))) =
      List.ofFn (fun i => price (full (point x)) (l.get i)) := by
    rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [e,List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => segment_norm x (l.get i)

lemma segment_bound (a : ℕ × ℕ) (j : Axis n) : ‖(segment a j).toComplex‖ ≤ 2 := by
  have h (k) : (diff a k j : ℝ) * (diff a k j : ℝ) ≤ 1 := by
    unfold diff pick
    split_ifs <;> norm_num
  rw [Complex.norm_def,Complex.normSq_apply]
  simp only [segment,GaussianInt.toComplex_re,GaussianInt.toComplex_im]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [h 0,h 1]⟩

end Hull.Difference
#print axioms Hull.Difference.edges_price
