import Pivot
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Hull.Newton.Pivot

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : Vec ι →ₗ[ℝ] E} {s : Finset ι} {r C : ℝ} (p : Pivot A s r C)

def residual (x : Vec ι) := A (p.Q x)
def level (i : ι) := ‖p.residual (axis i)‖

lemma peak {a : ℝ} (ha : 0 < a) (low : ∀ x, a * ‖x‖ ≤ ‖A x‖)
    (hs : s ≠ Finset.univ) :
    ∃ i ∉ s, a ≤ p.level i ∧ ∀ j, p.level j ≤ p.level i := by
  obtain ⟨j,_,hj⟩ := (Finset.ssubset_iff_of_subset (Finset.subset_univ s)).mp
    (lt_of_le_of_ne (Finset.subset_univ s) hs)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ p.level ⟨j,Finset.mem_univ _⟩
  have e : 1 ≤ ‖p.Q (axis j)‖ := by
    have t := norm_le_pi_norm (p.Q (axis j)) j
    rw [p.keep _ _ hj] at t
    simpa [axis] using t
  have l : a ≤ p.level i :=
    ((le_mul_of_one_le_right ha.le e).trans (low _)).trans (hi j (Finset.mem_univ _))
  refine ⟨i,fun h => ?_,l,fun k => hi k (Finset.mem_univ _)⟩
  simp [level,residual,p.kill i h] at l
  exact ha.not_ge l

def nextQ (i : ι) : Vec ι →ₗ[ℝ] Vec ι :=
  p.Q - (((proj (p.residual (axis i))).comp A).comp p.Q).smulRight (p.Q (axis i))

lemma next_apply (i : ι) (x : Vec ι) :
    p.nextQ i x = p.Q x - proj (p.residual (axis i)) (p.residual x) • p.Q (axis i) := rfl

def grow (ι : Type) [Fintype ι] (C : ℝ) := (2 + Fintype.card ι)*C

def advance (hc : 0 ≤ C) (i : ι) (hi : 0 < p.level i)
    (maximal : ∀ j, p.level j ≤ p.level i) :
    Pivot A (insert i s) (p.level i) (grow ι C) where
  Q := p.nextQ i
  keep x j h := by
    obtain ⟨a,b⟩ := not_or.mp (mt Finset.mem_insert.mpr h)
    rw [next_apply,Pi.sub_apply,p.keep _ _ b,Pi.smul_apply,p.keep _ _ b]
    simp [axis,a]
  kill j h := by
    rw [next_apply]
    rcases Finset.mem_insert.mp h with rfl|t
    · rw [proj_self hi,one_smul,sub_self]
    simp [residual,p.kill j t]
  contract x := by
    rw [next_apply,map_sub,map_smul]
    exact (proj_residual hi (p.residual x)).trans (p.contract x)
  small x := by
    let v := p.residual (axis i)
    have h : |proj v (p.residual x)| ≤ Fintype.card ι * ‖x‖ := by
      apply (mul_le_mul_iff_left₀ hi).mp
      exact (proj_bound hi _).trans (columns (A.comp p.Q) maximal x)
    rw [next_apply]
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have w : ‖p.Q (axis i)‖ ≤ C := by simpa [norm_axis] using p.small (axis i)
    apply (add_le_add (p.small x) (mul_le_mul h w (norm_nonneg _) (by positivity))).trans
    unfold grow
    nlinarith [mul_nonneg hc (norm_nonneg x)]
  inverse x := by
    let v := p.residual (axis i)
    have t : |proj v (p.residual x)| * p.level i ≤ ‖A x‖ :=
      (proj_bound hi _).trans (p.contract x)
    have w : ‖p.Q (axis i)‖ ≤ C := by simpa [norm_axis] using p.small (axis i)
    rw [next_apply,← sub_add]
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) hi.le).trans
    rw [mul_add,norm_smul,Real.norm_eq_abs]
    have b := (mul_le_mul_of_nonneg_right (p.bound i) (norm_nonneg (x-p.Q x))).trans (p.inverse x)
    have a := mul_le_mul t w (norm_nonneg _) (norm_nonneg _)
    change p.level i * _ ≤ _ at b
    unfold grow
    change _ + p.level i * (|proj v (p.residual x)| * _) ≤ _
    linarith only [a,b,show 0 ≤ (Fintype.card ι:ℝ)*C*‖A x‖ by positivity]
  bound j := by
    rw [next_apply,map_sub,map_smul]
    exact (proj_residual hi (p.residual (axis j))).trans (maximal j)

end Hull.Newton.Pivot
#print axioms Hull.Newton.Pivot.advance
