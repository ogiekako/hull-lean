import Per.Scan

/-!
# Translating a bounded convex set

A convex set `X` in the box `[lo, hi]` and its translate by `v` differ in area by at most
`4 (|v₀| (hi₁ - lo₁) + |v₁| (hi₀ - lo₀))` (`vol_symmDiff_tr`). The proof slices along an axis:
the sections are intervals, and an interval and its translate by `d` differ by at most `4 |d|`.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set
open scoped ENNReal symmDiff

noncomputable section

theorem continuous_pt' (c : Fin 2) (y : ℝ) : Continuous (fun s => Cham.pt c s y) :=
  continuous_pi fun i => by
    by_cases h : i = c
    · simp only [Cham.pt, h, if_true]; exact continuous_id
    · simp only [Cham.pt, h, if_false]; exact continuous_const

theorem pt_sub_pt (c : Fin 2) (s y d : ℝ) : Cham.pt c s y - Cham.pt c d 0 = Cham.pt c (s - d) y := by
  ext i
  by_cases h : i = c
  · subst h; simp
  · simp [Cham.pt, h]

/-- An interval and its translate. -/
theorem vol_symmDiff_interval {I : Set ℝ} (hI : I.OrdConnected) (hb : BddBelow I)
    (ha : BddAbove I) (d : ℝ) :
    volume (I ∆ {s | s - d ∈ I}) ≤ ENNReal.ofReal (4 * |d|) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := sInf I
  set M := sSup I
  have hsub : I ⊆ Icc m M := fun x hx => ⟨csInf_le hb hx, le_csSup ha hx⟩
  have hsup : Ioo m M ⊆ I := fun x hx => by
    obtain ⟨a, ha', hax⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨b, hb', hxb⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hI.out ha' hb' ⟨hax.le, hxb.le⟩
  have hd1 := le_abs_self d
  have hd2 := neg_abs_le d
  have h1 : I \ {s | s - d ∈ I} ⊆ Icc m (m + |d|) ∪ Icc (M - |d|) M := by
    rintro s ⟨hs, hs'⟩
    have := hsub hs
    by_cases hlo : s - d ≤ m
    · left; exact ⟨this.1, by linarith⟩
    · by_cases hhi : M ≤ s - d
      · right; exact ⟨by linarith, this.2⟩
      · exact absurd (hsup ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩) hs'
  have h2 : {s | s - d ∈ I} \ I ⊆ Icc (m + d) (m + d + |d|) ∪ Icc (M + d - |d|) (M + d) := by
    rintro s ⟨hs, hs'⟩
    have := hsub hs
    by_cases hlo : s ≤ m
    · left; exact ⟨by linarith [this.1], by linarith⟩
    · by_cases hhi : M ≤ s
      · right; exact ⟨by linarith, by linarith [this.2]⟩
      · exact absurd (hsup ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩) hs'
  have hA := (measure_mono (μ := volume) h1).trans (measure_union_le _ _)
  have hB := (measure_mono (μ := volume) h2).trans (measure_union_le _ _)
  rw [Real.volume_Icc, Real.volume_Icc] at hA hB
  have e : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
  have e' : ∀ a b : ℝ, a - (a - b) = b := fun a b => by ring
  rw [e, e'] at hA hB
  calc volume (I ∆ {s | s - d ∈ I})
      ≤ volume (I \ {s | s - d ∈ I}) + volume ({s | s - d ∈ I} \ I) := measure_union_le _ _
    _ ≤ (ENNReal.ofReal |d| + ENNReal.ofReal |d|) + (ENNReal.ofReal |d| + ENNReal.ofReal |d|) :=
        add_le_add hA hB
    _ = ENNReal.ofReal (4 * |d|) := by
        rw [← ENNReal.ofReal_add (abs_nonneg d) (abs_nonneg d),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

variable {X : Set P} (hX : Convex ℝ X) (hXm : MeasurableSet X) {lo hi : P}
  (hbox : ∀ x ∈ X, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
include hX hXm hbox

/-- A bounded convex set and its translate along an axis. -/
theorem vol_symmDiff_axis (c : Fin 2) (d : ℝ) :
    volume (X ∆ {x | x - Cham.pt c d 0 ∈ X}) ≤
      ENNReal.ofReal (4 * |d| * (hi c.rev - lo c.rev)) := by
  have hX' : MeasurableSet {x | x - Cham.pt c d 0 ∈ X} :=
    (measurable_id.sub_const _) hXm
  rw [lintegral_section c (hXm.symmDiff hX')]
  have hsec : ∀ y, volume {s | Cham.pt c s y ∈ X ∆ {x | x - Cham.pt c d 0 ∈ X}} ≤
      (Icc (lo c.rev) (hi c.rev)).indicator (fun _ => ENNReal.ofReal (4 * |d|)) y := by
    intro y
    have e : {s | Cham.pt c s y ∈ X ∆ {x | x - Cham.pt c d 0 ∈ X}} =
        {s | Cham.pt c s y ∈ X} ∆ {s | s - d ∈ {s | Cham.pt c s y ∈ X}} := by
      ext s
      simp only [Set.mem_symmDiff, mem_setOf_eq, pt_sub_pt]
    rw [e]
    by_cases hy : y ∈ Icc (lo c.rev) (hi c.rev)
    · rw [indicator_of_mem hy]
      refine vol_symmDiff_interval ?_ ⟨lo c, fun s hs => ?_⟩ ⟨hi c, fun s hs => ?_⟩ d
      · refine ⟨fun a ha b hb s hs => ?_⟩
        simp only [mem_setOf_eq] at ha hb ⊢
        rcases eq_or_lt_of_le hs.1 with h | h
        · rw [← h]; exact ha
        have hab : a < b := h.trans_le hs.2
        have hθ0 : 0 ≤ (s - a) / (b - a) := div_nonneg (by linarith [hs.1]) (by linarith)
        have hθ1 : (s - a) / (b - a) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith [hs.2]
        have hm := hX.add_smul_sub_mem ha hb ⟨hθ0, hθ1⟩
        convert hm using 1
        ext i
        by_cases hi' : i = c
        · subst hi'
          simp only [Cham.pt_self, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
          ring
        · simp [Cham.pt, hi']
      · have := (hbox _ hs c).1; simpa using this
      · have := (hbox _ hs c).2; simpa using this
    · rw [indicator_of_notMem hy]
      have : {s | Cham.pt c s y ∈ X} = ∅ := by
        ext s
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hs
        apply hy
        have := hbox _ hs c.rev
        simpa using this
      rw [this]
      simp
  calc ∫⁻ y, volume {s | Cham.pt c s y ∈ X ∆ {x | x - Cham.pt c d 0 ∈ X}}
      ≤ ∫⁻ y, (Icc (lo c.rev) (hi c.rev)).indicator (fun _ => ENNReal.ofReal (4 * |d|)) y :=
        lintegral_mono hsec
    _ = ENNReal.ofReal (4 * |d|) * volume (Icc (lo c.rev) (hi c.rev)) :=
        lintegral_indicator_const measurableSet_Icc _
    _ = ENNReal.ofReal (4 * |d| * (hi c.rev - lo c.rev)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]

/-- A bounded convex set and its translate. -/
theorem vol_symmDiff_shift (hlh : ∀ i, lo i ≤ hi i) (v : P) :
    volume (X ∆ {x | x - v ∈ X}) ≤
      ENNReal.ofReal (4 * |v 0| * (hi 1 - lo 1) + 4 * |v 1| * (hi 0 - lo 0)) := by
  set a := Cham.pt 0 (v 0) 0
  set b := Cham.pt 1 (v 1) 0
  have hv : v = a + b := by
    ext i; fin_cases i <;> simp [a, b, Cham.pt]
  have hsplit : X ∆ {x | x - v ∈ X} ⊆
      X ∆ {x | x - a ∈ X} ∪ (fun x => x + -a) ⁻¹' (X ∆ {x | x - b ∈ X}) := by
    refine (symmDiff_triangle X {x | x - a ∈ X} {x | x - v ∈ X}).trans (union_subset_union le_rfl ?_)
    intro x hx
    simp only [Set.mem_symmDiff, mem_setOf_eq, mem_preimage] at hx ⊢
    rw [hv] at hx
    rw [← sub_eq_add_neg, sub_sub]
    exact hx
  have hc0 : hi (0 : Fin 2).rev - lo (0 : Fin 2).rev = hi 1 - lo 1 := rfl
  have hc1 : hi (1 : Fin 2).rev - lo (1 : Fin 2).rev = hi 0 - lo 0 := rfl
  have h0 := vol_symmDiff_axis hX hXm hbox 0 (v 0)
  have h1 := vol_symmDiff_axis hX hXm hbox 1 (v 1)
  rw [hc0] at h0
  rw [hc1] at h1
  calc volume (X ∆ {x | x - v ∈ X})
      ≤ volume (X ∆ {x | x - a ∈ X}) + volume ((fun x => x + -a) ⁻¹' (X ∆ {x | x - b ∈ X})) :=
        (measure_mono hsplit).trans (measure_union_le _ _)
    _ = volume (X ∆ {x | x - a ∈ X}) + volume (X ∆ {x | x - b ∈ X}) := by
        rw [measure_preimage_add_right]
    _ ≤ ENNReal.ofReal (4 * |v 0| * (hi 1 - lo 1)) + ENNReal.ofReal (4 * |v 1| * (hi 0 - lo 0)) :=
        add_le_add h0 h1
    _ = ENNReal.ofReal (4 * |v 0| * (hi 1 - lo 1) + 4 * |v 1| * (hi 0 - lo 0)) := by
        have := hlh 0; have := hlh 1
        rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith))
          (mul_nonneg (by positivity) (by linarith))]

/-- Two translates of a bounded convex set. -/
theorem vol_symmDiff_tr (hlh : ∀ i, lo i ≤ hi i) (t1 t2 : P) :
    volume ({x | x - t1 ∈ X} ∆ {x | x - t2 ∈ X}) ≤
      ENNReal.ofReal (4 * |(t2 - t1) 0| * (hi 1 - lo 1) + 4 * |(t2 - t1) 1| * (hi 0 - lo 0)) := by
  have e : {x | x - t1 ∈ X} ∆ {x | x - t2 ∈ X} =
      (fun x => x + -t1) ⁻¹' (X ∆ {x | x - (t2 - t1) ∈ X}) := by
    ext x
    simp only [Set.mem_symmDiff, mem_setOf_eq, mem_preimage]
    have e2 : x - t1 - (t2 - t1) = x - t2 := by abel
    rw [← sub_eq_add_neg, e2]
  rw [e, measure_preimage_add_right]
  exact vol_symmDiff_shift hX hXm hbox hlh _

end

end Hull.Per
