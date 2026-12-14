import BoxDerivative
open scoped Classical
open Function Set Filter Topology
noncomputable section
namespace Hull.Gap

abbrev cube (ι : Type) := Icc (0 : Point ι) 1
variable {ι : Type} [Fintype ι] {f : Point ι → ℝ} {b : ℕ}

def Critical (g : ι → Point ι → ℝ) (u : ℝ) (x : Point ι) :=
  ∀ i, u * x i ^ 7 = u * x i ^ 6 + (x i - x i ^ 2) * g i x

lemma critical_at_min {g : ι → Point ι → ℝ} (u : ℝ)
    (der : ∀ i x, HasDerivAt (fun t => f (update x i t)) (g i x) (x i))
    {x : Point ι} (hx : x ∈ cube ι) (h : IsMinOn (perturb u f) (cube ι) x) :
    Critical g u x := by
  intro i
  by_cases a : x i = 0
  · simp [a]
  by_cases z : x i = 1
  · simp [z]
  have e : IsLocalMin (fun t => perturb u f (update x i t)) (x i) := by
    have hi : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm a)
    have hj : x i < 1 := lt_of_le_of_ne (hx.2 i) z
    filter_upwards [Icc_mem_nhds hi hj] with t ht
    simp only [update_eq_self]
    apply h
    constructor <;> intro j <;> by_cases he : j = i
    · subst j; rw [update_self]; exact ht.1
    · rw [update_of_ne he]; exact hx.1 j
    · subst j; rw [update_self]; exact ht.2
    rw [update_of_ne he]; exact hx.2 j
  have eq := e.hasDerivAt_eq_zero (perturb_deriv (g:=g i) x i u (der i x))
  rw [eq_neg_of_add_eq_zero_left eq]
  ring

omit [Fintype ι] in
lemma cube_min {F : Point ι → ℝ} (h : Continuous F) :
    ∃ x ∈ cube ι, IsMinOn F (cube ι) x :=
  isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by exact zero_le_one)) h.continuousOn

theorem critical_limit (hf : Form 4 b f) {y : Point ι} (hy : y ∈ cube ι)
    (hm : IsMinOn f (cube ι) y) :
    ∃ (g : ι → Point ι → ℝ) (z : ℝ → Point ι), (∀ i, Form 3 (4*b) (g i)) ∧
      (∀ u, Critical g u (z u)) ∧ Tendsto (fun u => f (z u)) (𝓝[>] 0) (𝓝 (f y)) := by
  choose g hg der using hf.derivative
  have hp (u : ℝ) : Continuous (perturb u f) := by
    have := hf.continuous
    unfold perturb
    fun_prop
  choose z hz h using fun u => cube_min (hp u)
  refine ⟨g,z,hg,fun u => critical_at_min u der (hz u) (h u),?_⟩
  have lim : Tendsto (fun u => perturb u f y) (𝓝[>] 0) (𝓝 (f y)) := by
    have c : Continuous (fun u => perturb u f y) := by unfold perturb; fun_prop
    simpa [perturb] using c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun u => hm (hz u)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have a : 0 < u := hu
  apply le_trans _ (h u hy)
  unfold perturb
  exact le_add_of_nonneg_right (by positivity)

end Hull.Gap
#print axioms Hull.Gap.critical_limit
