import Per.Scan

/-!
# Covering multiplicities and their `L¹` error

For finitely many sets `V k` and a region `G`, `mult V x` counts the sets containing `x`, and
`Err V G = ∫⁻ |mult V - 𝟙_G|` measures how far the `V k` are from tiling `G`.

* `Err_le`: the error is at most the uncovered area, the area outside `G` and the pairwise
  overlaps. For pieces with disjoint interiors inside `G` it is the uncovered area.
* `Err_move`: replacing each `V k` by `V' k` adds at most the areas of the symmetric differences.
  This is how pieces cut from a cell are glued back ("approximate gluing" in `lem:perlock`).
* `lintegral_section_fn`, `exists_line_fn`: by Fubini, a good line has a small one-dimensional
  error.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of sets containing `x`. -/
def mult (V : ι → Set P) (x : P) : ℝ := ∑ k, (V k).indicator (fun _ => (1 : ℝ)) x

/-- The pointwise deviation from tiling `G`. -/
def dev (V : ι → Set P) (G : Set P) (x : P) : ℝ≥0∞ :=
  ENNReal.ofReal |mult V x - G.indicator (fun _ => (1 : ℝ)) x|

/-- The `L¹` distance from a tiling of `G`. -/
def Err (V : ι → Set P) (G : Set P) : ℝ≥0∞ := ∫⁻ x, dev V G x

theorem ind_nonneg (A : Set P) (x : P) : 0 ≤ A.indicator (fun _ => (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem ind_le_one (A : Set P) (x : P) : A.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ A <;> simp [h]

theorem ofReal_ind (A : Set P) (x : P) :
    ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) x) = A.indicator 1 x := by
  by_cases h : x ∈ A <;> simp [h]

theorem lintegral_ofReal_ind {A : Set P} (hA : MeasurableSet A) :
    ∫⁻ x, ENNReal.ofReal (A.indicator (fun _ => (1 : ℝ)) x) = volume A := by
  simp_rw [ofReal_ind]
  rw [lintegral_indicator_one hA]

theorem measurable_ind {A : Set P} (hA : MeasurableSet A) :
    Measurable (A.indicator (fun _ => (1 : ℝ))) :=
  measurable_const.indicator hA

/-- Pointwise: `|mult - 𝟙_G|` is at most the uncovered part, the part outside `G`, and the
pairwise overlaps. -/
theorem dev_le_pt (V : ι → Set P) (G : Set P) (x : P) :
    |mult V x - G.indicator (fun _ => (1 : ℝ)) x| ≤
      (G \ ⋃ k, V k).indicator (fun _ => (1 : ℝ)) x +
      ∑ k, (V k \ G).indicator (fun _ => (1 : ℝ)) x +
      ∑ k, ∑ l, if k = l then 0 else (V k ∩ V l).indicator (fun _ => (1 : ℝ)) x := by
  classical
  set n := (Finset.univ.filter fun k => x ∈ V k).card with hn
  have hm : mult V x = n := by
    simp only [mult, Set.indicator_apply, hn, Finset.card_filter, Nat.cast_sum]
    push_cast; rfl
  have hpairs : ∑ k, ∑ l, (if k = l then 0 else (V k ∩ V l).indicator (fun _ => (1 : ℝ)) x) =
      (n : ℝ) * n - n := by
    have : ∀ k l, (if k = l then (0 : ℝ) else (V k ∩ V l).indicator (fun _ => (1 : ℝ)) x) =
        (V k).indicator (fun _ => (1 : ℝ)) x * (V l).indicator (fun _ => (1 : ℝ)) x -
          if k = l then (V k).indicator (fun _ => (1 : ℝ)) x else 0 := by
      intro k l
      by_cases hkl : k = l
      · subst hkl; by_cases h : x ∈ V k <;> simp [h]
      · by_cases h1 : x ∈ V k <;> by_cases h2 : x ∈ V l <;> simp [h1, h2, hkl]
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e : ∑ k, (V k).indicator (fun _ => (1 : ℝ)) x = n := by rw [← hm]; rfl
    rw [e]
  rw [hm, hpairs]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases hG : x ∈ G
  · simp only [Set.indicator_of_mem hG]
    by_cases hU : x ∈ ⋃ k, V k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hU
      have hn1 : 0 < n := by
        rw [hn]; exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [Set.indicator_of_notMem (fun h => h.2 hU)]
      have hs : 0 ≤ ∑ k, (V k \ G).indicator (fun _ => (1 : ℝ)) x :=
        Finset.sum_nonneg fun k _ => ind_nonneg _ _
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    · have hn0' : n = 0 := by
        rw [hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk; exact hU (mem_iUnion.2 ⟨k, hk⟩)
      rw [Set.indicator_of_mem (show x ∈ G \ ⋃ k, V k from ⟨hG, hU⟩), hn0']
      have hs : 0 ≤ ∑ k, (V k \ G).indicator (fun _ => (1 : ℝ)) x :=
        Finset.sum_nonneg fun k _ => ind_nonneg _ _
      simp only [Nat.cast_zero, zero_sub, abs_neg, abs_one, mul_zero, sub_zero]
      linarith
  · simp only [Set.indicator_of_notMem hG, sub_zero, abs_of_nonneg hn0]
    rw [Set.indicator_of_notMem (fun h => hG h.1)]
    have : ∑ k, (V k \ G).indicator (fun _ => (1 : ℝ)) x = n := by
      rw [← hm]; simp only [mult]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : x ∈ V k <;> simp [h, hG]
    rw [this]
    have : (n : ℝ) ≤ n * n := by exact_mod_cast Nat.le_mul_self n
    linarith

/-- **The error is at most the uncovered area, the area outside, and the overlaps.** -/
theorem Err_le (V : ι → Set P) (G : Set P) (hV : ∀ k, MeasurableSet (V k))
    (hG : MeasurableSet G) :
    Err V G ≤ volume (G \ ⋃ k, V k) + ∑ k, volume (V k \ G) +
      ∑ k, ∑ l, if k = l then 0 else volume (V k ∩ V l) := by
  classical
  unfold Err dev
  calc ∫⁻ x, ENNReal.ofReal |mult V x - G.indicator (fun _ => (1 : ℝ)) x|
      ≤ ∫⁻ x, (ENNReal.ofReal ((G \ ⋃ k, V k).indicator (fun _ => (1 : ℝ)) x) +
          ∑ k, ENNReal.ofReal ((V k \ G).indicator (fun _ => (1 : ℝ)) x) +
          ∑ k, ∑ l, if k = l then 0 else
            ENNReal.ofReal ((V k ∩ V l).indicator (fun _ => (1 : ℝ)) x)) := by
        apply lintegral_mono
        intro x
        refine (ENNReal.ofReal_le_ofReal (dev_le_pt V G x)).trans ?_
        rw [ENNReal.ofReal_add (add_nonneg (ind_nonneg _ _) (Finset.sum_nonneg fun k _ => ind_nonneg _ _)) (Finset.sum_nonneg fun k _ =>
            Finset.sum_nonneg fun l _ => by split_ifs <;> simp [ind_nonneg]),
          ENNReal.ofReal_add (ind_nonneg _ _) (Finset.sum_nonneg fun k _ => ind_nonneg _ _),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => ind_nonneg _ _),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => by
            split_ifs <;> simp [ind_nonneg])]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => by split_ifs <;> simp [ind_nonneg])]
        refine Finset.sum_le_sum fun l _ => ?_
        split_ifs <;> simp
    _ = _ := by
        have m1 : MeasurableSet (G \ ⋃ k, V k) := hG.diff (MeasurableSet.iUnion hV)
        rw [lintegral_add_left, lintegral_add_left, lintegral_finsetSum, lintegral_finsetSum,
          lintegral_ofReal_ind m1]
        · congr 1
          · congr 1
            refine Finset.sum_congr rfl fun k _ => lintegral_ofReal_ind ((hV k).diff hG)
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [lintegral_finsetSum]
            · refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs
              · simp
              · exact lintegral_ofReal_ind ((hV k).inter (hV l))
            · intro l _
              split_ifs
              · exact measurable_const
              · exact (measurable_ind ((hV k).inter (hV l))).ennreal_ofReal
        · intro k _
          refine Finset.measurable_sum _ fun l _ => ?_
          split_ifs
          · exact measurable_const
          · exact (measurable_ind ((hV k).inter (hV l))).ennreal_ofReal
        · intro k _; exact (measurable_ind ((hV k).diff hG)).ennreal_ofReal
        · exact (measurable_ind m1).ennreal_ofReal
        · exact ((measurable_ind m1).ennreal_ofReal).add
            (Finset.measurable_sum _ fun k _ => (measurable_ind ((hV k).diff hG)).ennreal_ofReal)

omit [DecidableEq ι] in
/-- **Moving the pieces.** -/
theorem Err_move (V V' : ι → Set P) (G : Set P) (hV : ∀ k, MeasurableSet (V k))
    (hV' : ∀ k, MeasurableSet (V' k)) :
    Err V' G ≤ Err V G + ∑ k, volume (symmDiff (V k) (V' k)) := by
  unfold Err dev
  have hpt : ∀ x, ENNReal.ofReal |mult V' x - G.indicator (fun _ => (1 : ℝ)) x| ≤
      ENNReal.ofReal |mult V x - G.indicator (fun _ => (1 : ℝ)) x| +
        ∑ k, ENNReal.ofReal ((symmDiff (V k) (V' k)).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => ind_nonneg _ _),
      ← ENNReal.ofReal_add (abs_nonneg _) (Finset.sum_nonneg fun k _ => ind_nonneg _ _)]
    apply ENNReal.ofReal_le_ofReal
    have e : mult V' x - G.indicator (fun _ => (1 : ℝ)) x =
        (mult V x - G.indicator (fun _ => (1 : ℝ)) x) +
          ∑ k, ((V' k).indicator (fun _ => (1 : ℝ)) x - (V k).indicator (fun _ => (1 : ℝ)) x) := by
      simp only [mult, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases h1 : x ∈ V k <;> by_cases h2 : x ∈ V' k <;>
      simp [h1, h2, Set.mem_symmDiff]
  calc ∫⁻ x, ENNReal.ofReal |mult V' x - G.indicator (fun _ => (1 : ℝ)) x|
      ≤ ∫⁻ x, (ENNReal.ofReal |mult V x - G.indicator (fun _ => (1 : ℝ)) x| +
        ∑ k, ENNReal.ofReal ((symmDiff (V k) (V' k)).indicator (fun _ => (1 : ℝ)) x)) :=
        lintegral_mono hpt
    _ ≤ _ := by
        rw [lintegral_add_right, lintegral_finsetSum]
        · refine add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
          exact lintegral_ofReal_ind ((hV k).symmDiff (hV' k))
        · intro k _; exact (measurable_ind ((hV k).symmDiff (hV' k))).ennreal_ofReal
        · exact Finset.measurable_sum _ fun k _ =>
            (measurable_ind ((hV k).symmDiff (hV' k))).ennreal_ofReal

/-! ## Lines -/

theorem symm_pt (c : Fin 2) (s y : ℝ) :
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (if c = 0 then (s, y) else (y, s)) =
      Cham.pt c s y := by
  ext i
  fin_cases c <;> fin_cases i <;> simp [Cham.pt, MeasurableEquiv.finTwoArrow]

theorem lintegral_section_fn (c : Fin 2) {f : P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ y, ∫⁻ s, f (Cham.pt c s y) := by
  have e := (volume_preserving_finTwoArrow ℝ).lintegral_comp_emb
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
    (f ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
  simp only [Function.comp, MeasurableEquiv.symm_apply_apply] at e
  have hm : Measurable (fun b : ℝ × ℝ => f ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm b)) :=
    hf.comp (MeasurableEquiv.finTwoArrow).symm.measurable
  rw [e, Measure.volume_eq_prod]
  by_cases hc : c = 0
  · rw [lintegral_prod_symm _ hm.aemeasurable]
    refine lintegral_congr fun y => lintegral_congr fun s => ?_
    rw [← symm_pt c s y, if_pos hc]
  · rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun y => lintegral_congr fun s => ?_
    rw [← symm_pt c s y, if_neg hc]

/-- **A good line**: if `∫⁻ f ≤ A`, some line of the band `(a, b)` outside `Bad` has
`∫⁻ f ≤ K` along it. -/
theorem exists_line_fn (c : Fin 2) {f : P → ℝ≥0∞} (hf : Measurable f) {A : ℝ}
    (hA : ∫⁻ x, f x ≤ ENNReal.ofReal A) {Bad : Set ℝ} (hBad : MeasurableSet Bad) {a b β K : ℝ}
    (hβ : volume Bad ≤ ENNReal.ofReal β) (hβ0 : 0 ≤ β) (hK : 0 ≤ K) (hA0 : 0 ≤ A)
    (hKA : A < K * (b - a - β)) :
    ∃ y ∈ Ioo a b, y ∉ Bad ∧ ∫⁻ s, f (Cham.pt c s y) ≤ ENNReal.ofReal K := by
  by_contra hno
  push Not at hno
  set S := Ioo a b \ Bad
  have hS : MeasurableSet S := measurableSet_Ioo.diff hBad
  have h1 : ENNReal.ofReal K * volume S ≤ ∫⁻ x, f x := by
    rw [lintegral_section_fn c hf, ← setLIntegral_const]
    refine (setLIntegral_mono' hS fun y hy => (hno y hy.1 hy.2).le).trans ?_
    exact setLIntegral_le_lintegral _ _
  have h2 : ENNReal.ofReal (b - a - β) ≤ volume S := by
    have : volume (Ioo a b) ≤ volume S + volume Bad := by
      calc volume (Ioo a b) ≤ volume (S ∪ Bad) := measure_mono (by
            intro y hy; by_cases h : y ∈ Bad
            · exact Or.inr h
            · exact Or.inl ⟨hy, h⟩)
        _ ≤ _ := measure_union_le _ _
    rw [Real.volume_Ioo] at this
    calc ENNReal.ofReal (b - a - β) ≤ ENNReal.ofReal (b - a) - ENNReal.ofReal β := by
          rw [← ENNReal.ofReal_sub _ hβ0]
      _ ≤ volume S := by
          rw [tsub_le_iff_right]
          exact this.trans (add_le_add le_rfl hβ)
  have h3 : ENNReal.ofReal (K * (b - a - β)) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul hK]
    exact (by gcongr : ENNReal.ofReal K * ENNReal.ofReal (b - a - β) ≤ ENNReal.ofReal K * volume S).trans (h1.trans hA)
  have := (ENNReal.ofReal_le_ofReal_iff hA0).1 h3
  linarith

end

end Hull.Per
