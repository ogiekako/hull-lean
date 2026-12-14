import Per.Mult

/-!
# Nearly tiled intervals in the `L¹` sense

Closed intervals `C k = [p k, p k + w k]` whose counting function is within `γ` of the indicator
of `[0, L]` in `L¹`. If `γ < w k`, the left end `p k` is within `3 γ` of the total length of the
intervals starting before it (`chord_L1`). Overlaps and gaps are allowed; this is the scanning
step of `lem:perlock` after the approximate gluing.
-/

namespace Hull.Per

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι : Type*}

/-- The real indicator on the line. -/
abbrev ind1 (A : Set ℝ) (s : ℝ) : ℝ := A.indicator (fun _ => (1 : ℝ)) s

theorem ind1_nonneg (A : Set ℝ) (s : ℝ) : 0 ≤ ind1 A s :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) s

theorem ind1_le_one (A : Set ℝ) (s : ℝ) : ind1 A s ≤ 1 := by
  by_cases h : s ∈ A <;> simp [ind1, h]

theorem ofReal_ind1 (A : Set ℝ) (s : ℝ) : ENNReal.ofReal (ind1 A s) = A.indicator 1 s := by
  by_cases h : s ∈ A <;> simp [ind1, h]

theorem lintegral_ind1 {A : Set ℝ} (B : Set ℝ) (hA : MeasurableSet A) :
    ∫⁻ s in B, ENNReal.ofReal (ind1 A s) = volume (A ∩ B) := by
  simp_rw [ofReal_ind1]
  rw [lintegral_indicator_one hA, Measure.restrict_apply hA]

theorem measurable_ind1 {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable fun s => ENNReal.ofReal (ind1 A s) :=
  (measurable_const.indicator hA).ennreal_ofReal

section

variable (S : Finset ι) (p w : ι → ℝ) (L : ℝ)

/-- The counting function of the intervals. -/
def cnt (s : ℝ) : ℝ := ∑ k ∈ S, ind1 (Icc (p k) (p k + w k)) s

theorem cnt_nonneg (s : ℝ) : 0 ≤ cnt S p w s := Finset.sum_nonneg fun _ _ => ind1_nonneg _ _

theorem lintegral_cnt (B : Set ℝ) :
    ∫⁻ s in B, ENNReal.ofReal (cnt S p w s) = ∑ k ∈ S, volume (Icc (p k) (p k + w k) ∩ B) := by
  simp_rw [cnt]
  have : ∀ s, ENNReal.ofReal (∑ k ∈ S, ind1 (Icc (p k) (p k + w k)) s) =
      ∑ k ∈ S, ENNReal.ofReal (ind1 (Icc (p k) (p k + w k)) s) := fun s =>
    ENNReal.ofReal_sum_of_nonneg fun k _ => ind1_nonneg _ _
  simp_rw [this]
  rw [lintegral_finsetSum _ (fun k _ => measurable_ind1 measurableSet_Icc)]
  exact Finset.sum_congr rfl fun k _ => lintegral_ind1 B measurableSet_Icc

variable {S p w L} {γ : ℝ}
  (hE : ∫⁻ s, ENNReal.ofReal |cnt S p w s - ind1 (Icc 0 L) s| ≤ ENNReal.ofReal γ)
include hE

theorem err_on (B : Set ℝ) :
    ∫⁻ s in B, ENNReal.ofReal |cnt S p w s - ind1 (Icc 0 L) s| ≤ ENNReal.ofReal γ :=
  (setLIntegral_le_lintegral _ _).trans hE

/-- Over any set `B`, the total length of the intervals is at most the length of `[0, L]` plus
the error. -/
theorem sum_vol_le (B : Set ℝ) :
    ∑ k ∈ S, volume (Icc (p k) (p k + w k) ∩ B) ≤ volume (Icc 0 L ∩ B) + ENNReal.ofReal γ := by
  rw [← lintegral_cnt, ← lintegral_ind1 B measurableSet_Icc]
  calc ∫⁻ s in B, ENNReal.ofReal (cnt S p w s)
      ≤ ∫⁻ s in B, (ENNReal.ofReal (ind1 (Icc 0 L) s) +
          ENNReal.ofReal |cnt S p w s - ind1 (Icc 0 L) s|) := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_add (ind1_nonneg _ _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (cnt S p w s - ind1 (Icc 0 L) s)])
    _ ≤ _ := by
        rw [lintegral_add_left (measurable_ind1 measurableSet_Icc)]
        exact add_le_add le_rfl (err_on hE B)

theorem vol_le_sum (B : Set ℝ) :
    volume (Icc 0 L ∩ B) ≤ ∑ k ∈ S, volume (Icc (p k) (p k + w k) ∩ B) + ENNReal.ofReal γ := by
  rw [← lintegral_cnt, ← lintegral_ind1 B measurableSet_Icc]
  calc ∫⁻ s in B, ENNReal.ofReal (ind1 (Icc 0 L) s)
      ≤ ∫⁻ s in B, (ENNReal.ofReal (cnt S p w s) +
          ENNReal.ofReal |cnt S p w s - ind1 (Icc 0 L) s|) := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_add (cnt_nonneg _ _ _ _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (cnt S p w s - ind1 (Icc 0 L) s)])
    _ ≤ _ := by
        have hm : Measurable fun s => ENNReal.ofReal (cnt S p w s) :=
          (Finset.measurable_sum _ fun k _ =>
            measurable_const.indicator measurableSet_Icc).ennreal_ofReal
        rw [lintegral_add_left hm]
        exact add_le_add le_rfl (err_on hE B)

/-- On an interval of the family, the others overlap it by at most the error. -/
theorem overlap_le [DecidableEq ι] {k : ι} (hk : k ∈ S) :
    ∑ k' ∈ S.erase k, volume (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k)) ≤
      ENNReal.ofReal γ := by
  set C := Icc (p k) (p k + w k)
  have h1 : ∑ k' ∈ S.erase k, volume (Icc (p k') (p k' + w k') ∩ C) =
      ∫⁻ s in C, ENNReal.ofReal (cnt (S.erase k) p w s) := (lintegral_cnt _ _ _ C).symm
  rw [h1]
  refine le_trans (setLIntegral_mono' measurableSet_Icc fun s hs => ?_) (err_on hE C)
  apply ENNReal.ofReal_le_ofReal
  have e : cnt S p w s = ind1 C s + cnt (S.erase k) p w s := by
    simp only [cnt]; rw [← Finset.add_sum_erase S _ hk]
  have hc : ind1 C s = 1 := by simp [ind1, C, hs]
  rw [e, hc]
  have := ind1_le_one (Icc 0 L) s
  rw [abs_of_nonneg (by linarith [cnt_nonneg (S.erase k) p w s])]
  linarith

/-- An interval of the family sticks out of `[0, L]` by at most the error. -/
theorem outside_le {k : ι} (hk : k ∈ S) (B : Set ℝ) (hB : Disjoint B (Icc 0 L)) :
    volume (Icc (p k) (p k + w k) ∩ B) ≤ ENNReal.ofReal γ := by
  have h := sum_vol_le hE B
  have h0 : Icc 0 L ∩ B = ∅ := by
    rw [inter_comm]; exact hB.inter_eq
  rw [h0, measure_empty, zero_add] at h
  exact (Finset.single_le_sum (f := fun k => volume (Icc (p k) (p k + w k) ∩ B))
    (fun _ _ => bot_le) hk).trans h

/-- **Left ends are sums of lengths.** -/
theorem chord_L1 (hw : ∀ k ∈ S, 0 ≤ w k) (hγ : 0 ≤ γ) {k : ι} (hk : k ∈ S) (hγw : γ < w k) :
    |p k - ∑ k' ∈ S.filter (fun k' => p k' < p k), w k'| ≤ 3 * γ := by
  classical
  set A := S.filter (fun k' => p k' < p k) with hA
  have hkA : k ∉ A := by simp [hA]
  have hAS : A ⊆ S.erase k := by
    intro k' hk'
    rw [hA, Finset.mem_filter] at hk'
    exact Finset.mem_erase.2 ⟨fun e => by rw [e] at hk'; exact lt_irrefl _ hk'.2, hk'.1⟩
  -- the overlaps
  have hov := overlap_le hE hk
  have hov' : ∑ k' ∈ A, volume (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k)) ≤
      ENNReal.ofReal γ :=
    (Finset.sum_le_sum_of_subset hAS).trans hov
  have hγ' : ENNReal.ofReal γ < ENNReal.ofReal (w k) := (ENNReal.ofReal_lt_ofReal_iff
    (by linarith)).2 hγw
  -- an interval before `p k` ends before `p k + w k`
  have hend : ∀ k' ∈ A, p k' + w k' ≤ p k + w k := by
    intro k' hk'
    by_contra hc
    push Not at hc
    have hlt : p k' < p k := (Finset.mem_filter.1 hk').2
    have hsub : Icc (p k) (p k + w k) ⊆ Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k) :=
      fun s hs => ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs⟩
    have := (measure_mono hsub).trans ((Finset.single_le_sum
      (f := fun k' => volume (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k)))
      (fun _ _ => bot_le) hk').trans hov')
    rw [Real.volume_Icc, show p k + w k - p k = w k by ring] at this
    exact absurd this (not_le.2 hγ')
  -- the total length before `p k`
  set F := ∑ k' ∈ S, (volume (Icc (p k') (p k' + w k') ∩ Iio (p k))).toReal with hF
  have hF1 : F ≤ ∑ k' ∈ A, w k' := by
    rw [hF, ← Finset.sum_filter_add_sum_filter_not S (fun k' => p k' < p k)]
    have h2 : ∑ k' ∈ S.filter (fun k' => ¬ p k' < p k),
        (volume (Icc (p k') (p k' + w k') ∩ Iio (p k))).toReal = 0 := by
      refine Finset.sum_eq_zero fun k' hk' => ?_
      have : Icc (p k') (p k' + w k') ∩ Iio (p k) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, -⟩, h2⟩
        exact (Finset.mem_filter.1 hk').2 (lt_of_le_of_lt h1 h2)
      simp [this]
    rw [h2, add_zero]
    refine Finset.sum_le_sum fun k' hk' => ?_
    have hw' := hw k' (Finset.mem_filter.1 hk').1
    calc (volume (Icc (p k') (p k' + w k') ∩ Iio (p k))).toReal
        ≤ (volume (Icc (p k') (p k' + w k'))).toReal :=
          ENNReal.toReal_mono (by simp) (measure_mono inter_subset_left)
      _ = w k' := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hF2 : ∑ k' ∈ A, w k' ≤ F + γ := by
    have hpt : ∀ k' ∈ A, w k' ≤ (volume (Icc (p k') (p k' + w k') ∩ Iio (p k))).toReal +
        (volume (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k))).toReal := by
      intro k' hk'
      have hw' := hw k' (Finset.mem_filter.1 hk').1
      have hsub : Icc (p k') (p k' + w k') ⊆ (Icc (p k') (p k' + w k') ∩ Iio (p k)) ∪
          (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k)) := by
        intro s hs
        by_cases h : s < p k
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, not_lt.1 h, hs.2.trans (hend k' hk')⟩
      have := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      rw [Real.volume_Icc] at this
      have e := (ENNReal.ofReal_le_iff_le_toReal (by
        exact ENNReal.add_ne_top.2 ⟨measure_ne_top_of_subset inter_subset_left (by simp),
          measure_ne_top_of_subset inter_subset_left (by simp)⟩)).1 this
      rw [ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_left (by simp))
        (measure_ne_top_of_subset inter_subset_left (by simp))] at e
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum
    have hFA : ∑ k' ∈ A, (volume (Icc (p k') (p k' + w k') ∩ Iio (p k))).toReal ≤ F :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => ENNReal.toReal_nonneg)
    have hOA : ∑ k' ∈ A, (volume (Icc (p k') (p k' + w k') ∩ Icc (p k) (p k + w k))).toReal ≤ γ := by
      rw [← ENNReal.toReal_sum (fun k' _ => measure_ne_top_of_subset inter_subset_right (by simp))]
      exact (ENNReal.toReal_le_of_le_ofReal hγ hov')
    linarith
  -- `F` against the length of `[0, L]` before `p k`
  have hfin : ∀ k', volume (Icc (p k') (p k' + w k') ∩ Iio (p k)) ≠ ⊤ :=
    fun k' => measure_ne_top_of_subset inter_subset_left (by simp)
  have hsumF : ∑ k' ∈ S, volume (Icc (p k') (p k' + w k') ∩ Iio (p k)) = ENNReal.ofReal F := by
    rw [hF, ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun k' _ => (ENNReal.ofReal_toReal (hfin k')).symm
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  -- `p k` is in `[-γ, L]`
  have hpL : p k ≤ L := by
    by_contra hc
    push Not at hc
    have := outside_le hE hk (Ioi L) (by
      rw [Set.disjoint_left]; intro s hs hs'; exact absurd hs'.2 (not_le.2 hs))
    have hsub : Ioc (p k) (p k + w k) ⊆ Icc (p k) (p k + w k) ∩ Ioi L :=
      fun s hs => ⟨⟨hs.1.le, hs.2⟩, lt_trans hc hs.1⟩
    have := (measure_mono hsub).trans this
    rw [Real.volume_Ioc, show p k + w k - p k = w k by ring] at this
    exact absurd this (not_le.2 hγ')
  have hp0 : -γ ≤ p k := by
    by_contra hc
    push Not at hc
    have := outside_le hE hk (Iio 0) (by
      rw [Set.disjoint_left]; intro s hs hs'; exact absurd hs'.1 (not_le.2 hs))
    have hsub : Ico (p k) (min 0 (p k + w k)) ⊆ Icc (p k) (p k + w k) ∩ Iio 0 :=
      fun s hs => ⟨⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have := (measure_mono hsub).trans this
    rw [Real.volume_Ico] at this
    have h3 := (ENNReal.ofReal_le_ofReal_iff hγ).1 this
    rcases min_cases 0 (p k + w k) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4] at h3 <;> linarith
  -- the length of `[0, L]` before `p k`
  set c := max 0 (p k) with hc
  have hcl : volume (Icc 0 L ∩ Iio (p k)) = ENNReal.ofReal c := by
    rcases le_total 0 (p k) with h | h
    · have : Icc 0 L ∩ Iio (p k) = Ico 0 (p k) := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h2⟩
      rw [this, Real.volume_Ico, hc, max_eq_right h, sub_zero]
    · have : Icc 0 L ∩ Iio (p k) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, -⟩, h2⟩; linarith
      rw [this, measure_empty, hc, max_eq_left h, ENNReal.ofReal_zero]
  have hc0 : 0 ≤ c := le_max_left _ _
  have u1 := sum_vol_le hE (Iio (p k))
  have u2 := vol_le_sum hE (Iio (p k))
  rw [hsumF, hcl, ← ENNReal.ofReal_add hc0 hγ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at u1
  rw [hsumF, hcl, ← ENNReal.ofReal_add hF0 hγ, ENNReal.ofReal_le_ofReal_iff (by linarith)] at u2
  have hcp : |c - p k| ≤ γ := by
    rw [hc]
    rcases le_total 0 (p k) with h | h
    · rw [max_eq_right h, sub_self, abs_zero]; exact hγ
    · rw [max_eq_left h, zero_sub, abs_neg, abs_of_nonpos h]; linarith
  rw [abs_le] at hcp ⊢
  constructor <;> linarith

end

end

end Hull.Per
