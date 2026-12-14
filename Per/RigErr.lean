import Per.Shift
import Per.RigBase

/-!
# The `L¹` error of a shrunken placement

* `Err_trans`: the error of one family against `G'` is at most the error of another against `G`
  plus the integral of any pointwise bound on the difference of the two deviations. The index
  types may differ, which lets pieces be split, merged, dropped or moved.
* `volume_line`: a line is null.
* `Cfg.Err_shrunk`: the shrunken pieces nearly tile the pocket (their error is the uncovered area).
* `Cfg.Err_full`: so do the full-size translated template pieces, up to `2 s` times their areas.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set
open scoped ENNReal symmDiff

noncomputable section

/-- The indicator of a set as a real function. -/
abbrev ind (A : Set P) (x : P) : ℝ := A.indicator (fun _ => (1 : ℝ)) x

theorem measurable_mult {ι : Type*} [Fintype ι] {V : ι → Set P} (hV : ∀ k, MeasurableSet (V k)) :
    Measurable (mult V) :=
  Finset.measurable_sum _ fun k _ => measurable_ind (hV k)

theorem measurable_dev {ι : Type*} [Fintype ι] {V : ι → Set P} (hV : ∀ k, MeasurableSet (V k))
    {G : Set P} (hG : MeasurableSet G) : Measurable (dev V G) :=
  (((measurable_mult hV).sub (measurable_ind hG)).norm).ennreal_ofReal

/-- **Transfer of the error.** -/
theorem Err_trans {ι ι' : Type*} [Fintype ι] [Fintype ι'] {V : ι → Set P} {V' : ι' → Set P}
    {G G' : Set P} (hV : ∀ k, MeasurableSet (V k)) (hG : MeasurableSet G) (g : P → ℝ≥0∞)
    (hpt : ∀ x, ENNReal.ofReal |(mult V' x - ind G' x) - (mult V x - ind G x)| ≤ g x) :
    Err V' G' ≤ Err V G + ∫⁻ x, g x := by
  unfold Err
  rw [← lintegral_add_left (measurable_dev hV hG)]
  refine lintegral_mono fun x => ?_
  unfold dev
  refine le_trans ?_ (add_le_add le_rfl (hpt x))
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have := abs_add_le (mult V x - ind G x) ((mult V' x - ind G' x) - (mult V x - ind G x))
  simp only [add_sub_cancel] at this
  exact this

theorem ofReal_abs_ind_sub_le (A B : Set P) (x : P) :
    ENNReal.ofReal |ind A x - ind B x| = (A ∆ B).indicator 1 x := by
  by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2, Set.mem_symmDiff]

/-! ## Null sets -/

theorem dot_cpt (a : P) (c : Fin 2) (s y : ℝ) :
    a ⬝ᵥ Cham.pt c s y = a c * s + a c.rev * y := by
  rw [dot_two]
  fin_cases c
  · simp [Cham.pt]
  · simp [Cham.pt]; ring

/-- A line is null. -/
theorem volume_line {a : P} (ha : a ≠ 0) (b : ℝ) : volume {x : P | a ⬝ᵥ x = b} = 0 := by
  have hm : MeasurableSet {x : P | a ⬝ᵥ x = b} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  obtain ⟨c, hc⟩ : ∃ c, a c ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rw [lintegral_section c hm]
  have h0 : ∀ y, volume {s | Cham.pt c s y ∈ {x : P | a ⬝ᵥ x = b}} = 0 := by
    intro y
    refine measure_mono_null (t := {(b - a c.rev * y) / a c}) ?_ (measure_singleton _)
    intro s hs
    simp only [mem_setOf_eq] at hs
    rw [dot_cpt] at hs
    rw [mem_singleton_iff, eq_div_iff hc]
    linarith
  simp only [h0, lintegral_zero]

/-! ## The shrunken placement -/

/-- The translate of a set. -/
abbrev tr (X : Set P) (v : P) : Set P := {x | x - v ∈ X}

theorem measurableSet_tr {X : Set P} (hX : MeasurableSet X) (v : P) : MeasurableSet (tr X v) :=
  (measurable_id.sub_const v) hX

theorem volume_tr (X : Set P) (v : P) : volume (tr X v) = volume X := by
  have e : tr X v = (fun x => x + -v) ⁻¹' X := by
    ext x; simp only [tr, mem_setOf_eq, mem_preimage, sub_eq_add_neg]
  rw [e, measure_preimage_add_right]

namespace Cfg

variable {π : PT} {C : Cfg π} {r : ℝ}

/-- Two shrunken pieces meet in a null set. -/
theorem OK.inter_null (hC : C.OK r) {j k : PPc π} (hjk : j ≠ k) :
    volume (HSet (C.V j) ∩ HSet (C.V k)) = 0 := by
  refine measure_mono_null (t := frontier (HSet (C.V j))) ?_
    ((convex_hSet _).addHaar_frontier volume)
  rintro x ⟨hxj, hxk⟩
  rw [frontier, (isClosed_hSet _).closure_eq]
  refine ⟨hxj, fun hint => hC.not_mem_of_interior hjk.symm hint hxk⟩

/-- **The shrunken pieces nearly tile the pocket.** -/
theorem Err_shrunk (hC : C.OK r) (hcov : ∃ β, π.CoverOK β) (hN : 0 ≤ π.N) :
    Err (fun k => HSet (C.V k)) (HSet π.pocket) ≤
      ENNReal.ofReal (2 * C.s) * volume (HSet π.pocket) := by
  classical
  refine (Err_le _ _ C.measurableSet_V (isClosed_hSet _).measurableSet).trans ?_
  have h1 : ∀ k, volume (HSet (C.V k) \ HSet π.pocket) = 0 := fun k => by
    rw [sdiff_eq_empty.2 (hC.inside k), measure_empty]
  have h2 : ∀ k l, (if k = l then 0 else volume (HSet (C.V k) ∩ HSet (C.V l))) = 0 :=
    fun k l => by
      split_ifs with h
      · rfl
      · exact hC.inter_null h
  simp only [h1, h2, Finset.sum_const_zero, add_zero]
  exact uncov_le hC hcov hN

/-- A shrunken piece lies in the full-size translated template piece. -/
theorem OK.V_sub (hC : C.OK r) (k : PPc π) :
    HSet (C.V k) ⊆ tr (HSet (π.L0 k)) (C.t k) := by
  rw [C.hSet_V hC.s1]
  rintro _ ⟨x, hx, rfl⟩
  simp only [tr, mem_setOf_eq, mp]
  have hc : C.c k ∈ HSet (π.L0 k) := fun q hq => by
    have := hC.margin k q hq
    have := mul_nonneg hC.r0.le (wt_nonneg q.1)
    linarith
  have e : x + C.t k + C.s • (C.c k - x) - C.t k = (1 - C.s) • x + C.s • C.c k := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [e]
  exact convex_hSet _ hx hc (by linarith [hC.s1]) hC.s0 (by ring)

/-- The area between a shrunken piece and the full-size translated piece. -/
theorem OK.volume_diff (hC : C.OK r) (k : PPc π) (hfin : volume (HSet (π.L0 k)) ≠ ⊤) :
    volume (tr (HSet (π.L0 k)) (C.t k) \ HSet (C.V k)) ≤
      ENNReal.ofReal (2 * C.s) * volume (HSet (π.L0 k)) := by
  have hs1 := hC.s1
  have hs0 := hC.s0
  rw [measure_sdiff (hC.V_sub k) (C.measurableSet_V k).nullMeasurableSet
    (ne_top_of_le_ne_top (by rw [volume_tr]; exact hfin) (measure_mono (hC.V_sub k))),
    volume_tr, C.volume_V hs1]
  calc volume (HSet (π.L0 k)) - ENNReal.ofReal ((1 - C.s) ^ 2) * volume (HSet (π.L0 k))
      = ENNReal.ofReal (1 - (1 - C.s) ^ 2) * volume (HSet (π.L0 k)) := by
        rw [ENNReal.ofReal_sub _ (sq_nonneg _), ENNReal.ofReal_one, ENNReal.sub_mul
          (fun _ _ => hfin), one_mul]
    _ ≤ _ := by
        gcongr
        nlinarith

/-- **The full-size translated template pieces nearly tile the pocket.** -/
theorem Err_full (hC : C.OK r) (hcov : ∃ β, π.CoverOK β) (hN : 0 ≤ π.N)
    (hfin : ∀ k, volume (HSet (π.L0 k)) ≠ ⊤) :
    Err (fun k => tr (HSet (π.L0 k)) (C.t k)) (HSet π.pocket) ≤
      ENNReal.ofReal (2 * C.s) * volume (HSet π.pocket) +
        ∑ k, ENNReal.ofReal (2 * C.s) * volume (HSet (π.L0 k)) := by
  classical
  refine (Err_move _ _ _ C.measurableSet_V
    (fun k => measurableSet_tr (isClosed_hSet _).measurableSet _)).trans ?_
  refine add_le_add (Err_shrunk hC hcov hN) (Finset.sum_le_sum fun k _ => ?_)
  rw [symmDiff_of_le (hC.V_sub k)]
  exact hC.volume_diff k (hfin k)

end Cfg

end

end Hull.Per
