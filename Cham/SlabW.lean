import Cham.Slab

/-!
# Area between two polylines, without comparing them

`volume_ge_trap` needs the lower polyline below the upper one. Where they cross, the region
between them is only smaller than the difference of the trapezoid sums suggests in the wrong
direction, so the comparison can be dropped: the volume of the region between `f` and `g` is the
integral of `(g - f)⁺`, which is at least the integral of `g - f`. We also split trapezoid sums
at a shared vertex.
-/

namespace Hull.Cham

open Set MeasureTheory

noncomputable section

theorem ofReal_integral_le {f : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s) :
    ENNReal.ofReal (∫ x in s, f x) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) := by
  have hp : IntegrableOn (fun x => max (f x) 0) s := Integrable.pos_part hf
  have h1 : ∫ x in s, f x ≤ ∫ x in s, max (f x) 0 :=
    integral_mono hf hp fun x => le_max_left _ _
  have h2 : ENNReal.ofReal (∫ x in s, max (f x) 0) = ∫⁻ x in s, ENNReal.ofReal (max (f x) 0) :=
    ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall fun x => le_max_right _ _)
  have h3 : (fun x => ENNReal.ofReal (max (f x) 0)) = fun x => ENNReal.ofReal (f x) := by
    funext x
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  calc ENNReal.ofReal (∫ x in s, f x) ≤ ENNReal.ofReal (∫ x in s, max (f x) 0) :=
        ENNReal.ofReal_le_ofReal h1
    _ = _ := by rw [h2, h3]

/-- **Area between two polylines**, without assuming that one is below the other. -/
theorem volume_ge_trap' {S : Set P} (hS : Convex ℝ S) (p q : ℝ × ℝ) (U Lw : List (ℝ × ℝ))
    (hU : Incr (p :: U)) (hL : Incr (q :: Lw)) (h1 : p.1 = q.1)
    (h2 : lastX (p :: U) = lastX (q :: Lw))
    (hmU : ∀ r ∈ p :: U, (![r.1, r.2] : P) ∈ S) (hmL : ∀ r ∈ q :: Lw, (![r.1, r.2] : P) ∈ S) :
    ENNReal.ofReal (trap (p :: U) - trap (q :: Lw)) ≤ volume S := by
  set a := p.1
  set b := lastX (p :: U)
  have hab : a ≤ b := le_lastX p U hU
  set f := pl (q :: Lw)
  set g := pl (p :: U)
  have hf := continuous_pl _ hL
  have hg := continuous_pl _ hU
  have hreg : volume (regionBetween f g (Icc a b)) =
      ∫⁻ x in Icc a b, ENNReal.ofReal ((g - f) x) :=
    volume_regionBetween_eq_lintegral hf.measurable.aemeasurable hg.measurable.aemeasurable
      measurableSet_Icc
  have hint : ∫ x in Icc a b, (g - f) x = trap (p :: U) - trap (q :: Lw) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      integral_pl p U hU]
    rw [show a = q.1 from h1, show b = lastX (q :: Lw) from h2, integral_pl q Lw hL]
  have hle := ofReal_integral_le (f := g - f) (s := Icc a b)
    ((hg.sub hf).integrableOn_Icc)
  rw [hint, ← hreg] at hle
  refine hle.trans ?_
  have hmeas : MeasurableSet (regionBetween f g (Icc a b)) :=
    measurableSet_regionBetween hf.measurable hg.measurable measurableSet_Icc
  rw [← (volume_preserving_finTwoArrow ℝ).measure_preimage hmeas.nullMeasurableSet]
  refine measure_mono fun y hy => ?_
  simp only [mem_preimage, regionBetween, mem_setOf_eq, MeasurableEquiv.finTwoArrow_apply,
    mem_Ioo, mem_Icc] at hy
  obtain ⟨⟨hy0, hy1⟩, hlo, hhi⟩ := hy
  have hA := mem_pl hS q Lw hL hmL (y 0) (h1 ▸ hy0) (h2 ▸ hy1)
  have hB := mem_pl hS p U hU hmU (y 0) hy0 hy1
  set θ := (y 1 - f (y 0)) / (g (y 0) - f (y 0))
  have hd : 0 < g (y 0) - f (y 0) := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
  have hseg := hS hA hB (sub_nonneg.2 hθ1) hθ0 (by ring : (1 - θ) + θ = 1)
  convert hseg using 1
  funext c
  have hθ : θ * (g (y 0) - f (y 0)) = y 1 - f (y 0) := div_mul_cancel₀ _ hd.ne'
  fin_cases c
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    change y 1 = (1 - θ) * f (y 0) + θ * g (y 0)
    linear_combination -hθ

/-! ## Splitting at a shared vertex -/

theorem trap_split (q : ℝ × ℝ) (b : List (ℝ × ℝ)) :
    ∀ a : List (ℝ × ℝ), trap (a ++ q :: b) = trap (a ++ [q]) + trap (q :: b)
  | [] => by simp [trap]
  | [x] => by simp [trap]
  | x :: y :: a => by
    have ih := trap_split q b (y :: a)
    simp only [List.cons_append] at ih ⊢
    rw [trap, trap, ih]
    ring

theorem lastX_split (q : ℝ × ℝ) (b : List (ℝ × ℝ)) :
    ∀ a : List (ℝ × ℝ), lastX (a ++ q :: b) = lastX (q :: b)
  | [] => rfl
  | [x] => rfl
  | x :: y :: a => by
    have ih := lastX_split q b (y :: a)
    simp only [List.cons_append] at ih ⊢
    rw [lastX, ih]

theorem incr_split (q : ℝ × ℝ) (b : List (ℝ × ℝ)) :
    ∀ a : List (ℝ × ℝ), Incr (a ++ [q]) → Incr (q :: b) → Incr (a ++ q :: b)
  | [], _, h => h
  | [x], h1, h2 => by
    simp only [List.cons_append, List.nil_append] at h1 ⊢
    exact List.IsChain.cons_cons (incr_head h1) h2
  | x :: y :: a, h1, h2 => by
    simp only [List.cons_append] at h1 ⊢
    have ih := incr_split q b (y :: a) (incr_tail h1) h2
    simp only [List.cons_append] at ih
    exact List.IsChain.cons_cons (incr_head h1) ih

/-- Raising a polyline by `c` raises its trapezoid sum by `c` times its width. -/
theorem trap_lift (c : ℝ) : ∀ (p : ℝ × ℝ) (l : List (ℝ × ℝ)),
    trap ((p :: l).map fun r => (r.1, r.2 + c)) = trap (p :: l) + c * (lastX (p :: l) - p.1)
  | p, [] => by simp [trap, lastX]
  | p, q :: l => by
    have ih := trap_lift c q l
    simp only [List.map_cons] at ih ⊢
    rw [trap, trap, ih, show lastX (p :: q :: l) = lastX (q :: l) from rfl]
    ring

end

end Hull.Cham
