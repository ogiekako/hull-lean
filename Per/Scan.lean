import Cham.GridRigid

/-!
# Scanning lines

Two tools of the recovery of the grid in `lem:perlock`.

* **Nearly tiled intervals.** Closed intervals with disjoint interiors, starting after `-η`. The
  intervals to the left of a point `a` have total length at most `a + η` if they end before `a`
  (`chord_le`), and at least `a - γ` if they cover `[0, a)` up to measure `γ` (`chord_ge`).
* **Good lines.** By Fubini, a measurable set of area `A` meets some line of a band of width `m`
  (avoiding a set of parameters of measure `β < m`) in measure at most `K` once `K (m - β) > A`
  (`exists_line`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set

noncomputable section

section Chords

variable {ι : Type*} (S : Finset ι) (p w : ι → ℝ)

/-- Disjoint open intervals inside `[-η, a]` have total length at most `a + η`. -/
theorem chord_le {a η : ℝ} (hw : ∀ k ∈ S, 0 ≤ w k)
    (hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ s, p k < s → s < p k + w k → p k' < s →
      s < p k' + w k' → False)
    (hlo : ∀ k ∈ S, -η ≤ p k) (hA : ∀ k ∈ S, p k < a → p k + w k ≤ a) (ha : -η ≤ a) :
    ∑ k ∈ S.filter (fun k => p k < a), w k ≤ a + η := by
  classical
  set A := S.filter (fun k => p k < a) with hAdef
  have hwA : ∀ k ∈ A, 0 ≤ w k := fun k hk => hw k (Finset.mem_filter.1 hk).1
  have hsum : ENNReal.ofReal (∑ k ∈ A, w k) = ∑ k ∈ A, ENNReal.ofReal (w k) :=
    ENNReal.ofReal_sum_of_nonneg hwA
  have h1 : ⋃ k ∈ A, Ioo (p k) (p k + w k) ⊆ Icc (-η) a := by
    intro s hs
    simp only [mem_iUnion] at hs
    obtain ⟨k, hk, hs1, hs2⟩ := hs
    obtain ⟨hkS, hka⟩ := Finset.mem_filter.1 hk
    exact ⟨by linarith [hlo k hkS], by linarith [hA k hkS hka]⟩
  have h2 := measure_mono (μ := volume) h1
  rw [measure_biUnion_finset] at h2
  · simp only [Real.volume_Ioo, add_sub_cancel_left, Real.volume_Icc] at h2
    rw [← hsum] at h2
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h2
    linarith
  · intro k hk k' hk' hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro s ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hdisj k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1 hne s h1 h2 h3 h4
  · exact fun k _ => measurableSet_Ioo

/-- Intervals covering `[0, a)` up to measure `γ` have total length at least `a - γ`. -/
theorem chord_ge {a γ : ℝ} (hw : ∀ k ∈ S, 0 ≤ w k) (hγ : 0 ≤ γ)
    (hcov : volume (Ico 0 a \ ⋃ k ∈ S, Icc (p k) (p k + w k)) ≤ ENNReal.ofReal γ) :
    a ≤ ∑ k ∈ S.filter (fun k => p k < a), w k + γ := by
  classical
  set A := S.filter (fun k => p k < a) with hAdef
  have hwA : ∀ k ∈ A, 0 ≤ w k := fun k hk => hw k (Finset.mem_filter.1 hk).1
  have hsum : ENNReal.ofReal (∑ k ∈ A, w k) = ∑ k ∈ A, ENNReal.ofReal (w k) :=
    ENNReal.ofReal_sum_of_nonneg hwA
  have h1 : Ico 0 a ⊆ (Ico 0 a \ ⋃ k ∈ S, Icc (p k) (p k + w k)) ∪
      ⋃ k ∈ A, Icc (p k) (p k + w k) := by
    intro s hs
    by_cases hc : s ∈ ⋃ k ∈ S, Icc (p k) (p k + w k)
    · right
      simp only [mem_iUnion] at hc ⊢
      obtain ⟨k, hk, h1, h2⟩ := hc
      exact ⟨k, Finset.mem_filter.2 ⟨hk, by linarith [hs.2]⟩, h1, h2⟩
    · left; exact ⟨hs, hc⟩
  have h2 := (measure_mono (μ := volume) h1).trans ((measure_union_le _ _).trans
    (add_le_add hcov (measure_biUnion_finset_le A fun k => Icc (p k) (p k + w k))))
  simp only [Real.volume_Ico, sub_zero, Real.volume_Icc, add_sub_cancel_left] at h2
  rw [← hsum] at h2
  rw [← ENNReal.ofReal_add hγ (Finset.sum_nonneg hwA)] at h2
  have := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hγ (Finset.sum_nonneg hwA))).1 h2
  linarith

/-- **Nearly tiled intervals.** The left end of an interval of positive length is within
`max η γ` of the total length to its left. -/
theorem chord_near {η γ : ℝ} (hw : ∀ k ∈ S, 0 < w k)
    (hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ s, p k < s → s < p k + w k → p k' < s →
      s < p k' + w k' → False)
    (hlo : ∀ k ∈ S, -η ≤ p k) (hγ : 0 ≤ γ)
    (hcov : ∀ a, 0 ≤ a → volume (Ico 0 a \ ⋃ k ∈ S, Icc (p k) (p k + w k)) ≤ ENNReal.ofReal γ)
    {k : ι} (hk : k ∈ S) :
    |p k - ∑ k' ∈ S.filter (fun k' => p k' < p k), w k'| ≤ max η γ := by
  classical
  have hw' : ∀ k ∈ S, 0 ≤ w k := fun k hk => (hw k hk).le
  have hA : ∀ k' ∈ S, p k' < p k → p k' + w k' ≤ p k := by
    intro k' hk' hlt
    by_contra hgt
    push Not at hgt
    have hne : k ≠ k' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hm : p k < min (p k + w k) (p k' + w k') := lt_min (by linarith [hw k hk]) hgt
    exact hdisj k hk k' hk' hne ((p k + min (p k + w k) (p k' + w k')) / 2) (by linarith)
      (by linarith [min_le_left (p k + w k) (p k' + w k')]) (by linarith)
      (by linarith [min_le_right (p k + w k) (p k' + w k')])
  have hle := chord_le S p w hw' hdisj hlo hA (hlo k hk)
  rw [abs_le]
  constructor
  · have := le_max_left η γ; linarith
  · rcases le_or_gt 0 (p k) with h0 | h0
    · have := chord_ge S p w hw' hγ (hcov _ h0)
      have := le_max_right η γ; linarith
    · have : 0 ≤ ∑ k' ∈ S.filter (fun k' => p k' < p k), w k' :=
        Finset.sum_nonneg fun k' hk' => hw' k' (Finset.mem_filter.1 hk').1
      have := le_max_right η γ; linarith

end Chords

/-! ## Good lines -/

theorem lintegral_section (c : Fin 2) {U : Set P} (hU : MeasurableSet U) :
    volume U = ∫⁻ y, volume {s | Cham.pt c s y ∈ U} := by
  have e := (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv
    ((MeasurableEquiv.finTwoArrow).symm ⁻¹' U)
  have hpre : (MeasurableEquiv.finTwoArrow (α := ℝ)) ⁻¹' ((MeasurableEquiv.finTwoArrow).symm ⁻¹' U)
      = U := by
    ext x; simp only [mem_preimage, MeasurableEquiv.symm_apply_apply]
  rw [hpre] at e
  rw [e]
  have hU' : MeasurableSet ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹' U) :=
    (MeasurableEquiv.finTwoArrow).symm.measurable hU
  fin_cases c
  · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply_symm hU']
    congr 1; funext y; congr 1; ext s
    simp only [mem_preimage, mem_setOf_eq]
    congr! 1
    funext i; fin_cases i <;> rfl
  · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply hU']
    congr 1; funext y; congr 1; ext s
    simp only [mem_preimage, mem_setOf_eq]
    congr! 1
    funext i; fin_cases i <;> rfl

/-- **A good line.** -/
theorem exists_line (c : Fin 2) {U : Set P} (hU : MeasurableSet U) {A : ℝ}
    (hA : volume U ≤ ENNReal.ofReal A) {Bad : Set ℝ} (hBad : MeasurableSet Bad) {a b β K : ℝ}
    (hβ : volume Bad ≤ ENNReal.ofReal β) (hβ0 : 0 ≤ β) (hK : 0 ≤ K) (hA0 : 0 ≤ A)
    (hKA : A < K * (b - a - β)) :
    ∃ y ∈ Ioo a b, y ∉ Bad ∧ volume {s | Cham.pt c s y ∈ U} ≤ ENNReal.ofReal K := by
  by_contra hno
  push Not at hno
  set S := Ioo a b \ Bad
  have hS : MeasurableSet S := measurableSet_Ioo.diff hBad
  have h1 : ENNReal.ofReal K * volume S ≤ volume U := by
    rw [lintegral_section c hU, ← setLIntegral_const]
    refine (setLIntegral_mono' hS fun y hy => (hno y hy.1 hy.2).le).trans ?_
    exact setLIntegral_le_lintegral _ _
  have h2 : ENNReal.ofReal (b - a - β) ≤ volume S := by
    have : volume (Ioo a b) ≤ volume S + volume Bad := by
      refine (measure_mono ?_).trans (measure_union_le S Bad)
      intro y hy; by_cases hb : y ∈ Bad
      · right; exact hb
      · left; exact ⟨hy, hb⟩
    rw [Real.volume_Ioo] at this
    have h3 := this.trans (add_le_add le_rfl hβ)
    rw [ENNReal.ofReal_sub _ hβ0]
    exact tsub_le_iff_right.2 h3
  have h4 : ENNReal.ofReal (K * (b - a - β)) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul hK]
    calc ENNReal.ofReal K * ENNReal.ofReal (b - a - β) ≤ ENNReal.ofReal K * volume S := by
          gcongr
      _ ≤ _ := h1.trans hA
  have := (ENNReal.ofReal_le_ofReal_iff hA0).1 h4
  linarith

end

end Hull.Per
