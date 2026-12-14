import Alignment

open Set
noncomputable section
namespace Hull.Calibration

variable {ι : Type} [Fintype ι] {n : ℕ} {E : Fin n → Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

def residual (v : ∀ j, ι → E j) (a : ι → ℝ) (j : Fin n) := ∑ i, a i • v j i

structure Control (v : ∀ j, ι → E j) (groups : Fin n → Set ι) (out : Set ι)
    (M η : ℝ) : Prop where
  pos : 0 < η
  bound : ∀ j i, ‖v j i‖ ≤ M
  span : ∀ j, Metric.closedBall (0 : E j) η ⊆ convexHull ℝ (v j '' groups j)
  earlier : ∀ j k, j < k → ∀ i ∈ groups j, v k i = 0
  separate : ∀ j, Disjoint out (groups j)

variable {v : ∀ j, ι → E j} {M η : ℝ} {out : Set ι} {groups : Fin n → Set ι}

lemma Control.step (h : Control v groups out M η) (j : Fin n) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (zero : ∀ k > j, residual v a k = 0) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i ∈ out, b i = a i) ∧
      (∀ k ≥ j, residual v b k = 0) ∧ ∑ i, b i ≤ (∑ i, a i)*(1+M/η) := by
  obtain ⟨d,hd,supp,len,eq⟩ := cancel h.pos (h.span j) (residual v a j)
  refine ⟨fun i => a i+d i,fun i => add_nonneg (ha i) (hd i),
    fun i hi => add_eq_left.mpr (supp i (disjoint_left.mp (h.separate j) hi)),?_,?_⟩
  · intro k hk
    simp only [residual,add_smul,Finset.sum_add_distrib]
    rcases hk.eq_or_lt with e|e
    · subst k; rw [eq]; exact add_neg_cancel _
    have e' : ∑ i, d i • v k i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases mem : i ∈ groups j
      · rw [h.earlier j k e i mem,smul_zero]
      · rw [supp i mem,zero_smul]
    rw [e',add_zero]; exact zero k e
  · have bd : ‖residual v a j‖ ≤ (∑ i, a i)*M := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
      exact mul_le_mul_of_nonneg_left (h.bound j i) (ha i)
    rw [Finset.sum_add_distrib,len,mul_add,mul_one,← mul_div_assoc]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right bd h.pos.le)

/-- Descend through the groups, keeping the rows already balanced at zero. -/
lemma Control.reverse (h : Control v groups out M η) (hm : 0 ≤ M)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (k : ℕ) (hk : k ≤ n) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i ∈ out, b i = a i) ∧
      (∀ j : Fin n, n-k ≤ j.val → residual v b j = 0) ∧
        ∑ i, b i ≤ (∑ i, a i)*(1+M/η)^k := by
  induction k with
  | zero => exact ⟨a,ha,fun _ _ => rfl,fun j hj => by omega,by simp⟩
  | succ k ih =>
    obtain ⟨b,hb,p,z,bd⟩ := ih (by omega)
    let j : Fin n := ⟨n-(k+1),by omega⟩
    have hzero (l : Fin n) (hl : j < l) : residual v b l = 0 := by
      apply z
      have : n-(k+1) < l.val := hl
      omega
    obtain ⟨c,hc,q,w,cd⟩ := h.step j b hb hzero
    refine ⟨c,hc,fun i hi => (q i hi).trans (p i hi),fun i hi => w i hi,?_⟩
    rw [pow_succ,← mul_assoc]
    exact cd.trans (mul_le_mul_of_nonneg_right bd (add_nonneg zero_le_one
      (div_nonneg hm h.pos.le)))

theorem Control.complete (h : Control v groups out M η) (hm : 0 ≤ M)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (spare : ι) (free : spare ∉ out)
    (hs : ∀ j, v j spare = 0) {C : ℝ} (cap : (∑ i, a i)*(1+M/η)^n ≤ C) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i) ∧ (∀ i ∈ out, b i = a i) ∧
      (∀ j, residual v b j = 0) ∧ ∑ i, b i = C := by
  classical
  obtain ⟨b,hb,p,z,bd⟩ := h.reverse hm a ha n le_rfl
  let d := C - ∑ i, b i
  have hd : 0 ≤ d := sub_nonneg.mpr (bd.trans cap)
  refine ⟨fun i => b i + if i = spare then d else 0,
    fun i => add_nonneg (hb i) (ite_nonneg hd le_rfl),?_,?_,?_⟩
  · intro i hi
    have ne : i ≠ spare := by rintro rfl; contradiction
    simp [ne,p i hi]
  · intro j
    have hz := z j (by omega)
    simp only [residual] at hz ⊢
    simp [add_smul,ite_smul,Finset.sum_add_distrib,hz,hs]
  · rw [Finset.sum_add_distrib]; simp [d]

end Hull.Calibration
#print axioms Hull.Calibration.Control.complete
