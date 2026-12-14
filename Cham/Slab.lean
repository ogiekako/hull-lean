import Cham.Bridge

/-!
# Area below a polyline

The soundness of the area reduction bounds the area of the convex hull from below by the region
between two polylines whose vertices lie in the hull: a lower one through the bottom of the base
and an upper one through the wall tops and the tips (`sec:pay`). The area of that region is the
difference of the trapezoid sums of the two polylines.
-/

namespace Hull.Cham

open Set MeasureTheory

noncomputable section

/-- Linear interpolation through points in order of abscissa. -/
def pl : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [p], _ => p.2
  | p :: q :: rest, x =>
    if x ≤ q.1 then p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1) else pl (q :: rest) x

/-- The trapezoid sum of a polyline. -/
def trap : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => (q.1 - p.1) * (p.2 + q.2) / 2 + trap (q :: rest)

/-- The abscissa of the last point. -/
def lastX : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [p] => p.1
  | _ :: q :: rest => lastX (q :: rest)

/-- Strictly increasing abscissae. -/
def Incr (l : List (ℝ × ℝ)) : Prop := List.IsChain (fun p q : ℝ × ℝ => p.1 < q.1) l

theorem incr_tail {p : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Incr (p :: l)) : Incr l :=
  List.IsChain.tail h

theorem incr_head {p q : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : Incr (p :: q :: l)) : p.1 < q.1 :=
  (List.isChain_cons_cons.1 h).1

theorem pl_cons_cons_le {p q : ℝ × ℝ} {rest : List (ℝ × ℝ)} {x : ℝ} (hx : x ≤ q.1) :
    pl (p :: q :: rest) x = p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1) := by
  simp [pl, hx]

theorem pl_cons_cons_gt {p q : ℝ × ℝ} {rest : List (ℝ × ℝ)} {x : ℝ} (hx : q.1 < x) :
    pl (p :: q :: rest) x = pl (q :: rest) x := by
  simp [pl, not_le.2 hx]

/-- The polyline passes through its first point. -/
theorem pl_head (p : ℝ × ℝ) : ∀ rest : List (ℝ × ℝ), Incr (p :: rest) → pl (p :: rest) p.1 = p.2
  | [], _ => rfl
  | q :: rest, h => by
    have hpq : p.1 < q.1 := incr_head h
    rw [pl_cons_cons_le hpq.le, sub_self, mul_zero, add_zero]

theorem le_lastX : ∀ (p : ℝ × ℝ) (rest : List (ℝ × ℝ)), Incr (p :: rest) → p.1 ≤ lastX (p :: rest)
  | _, [], _ => le_rfl
  | p, q :: rest, h => by
    have hpq : p.1 < q.1 := incr_head h
    exact hpq.le.trans (le_lastX q rest (incr_tail h))

theorem continuous_pl : ∀ l : List (ℝ × ℝ), Incr l → Continuous (pl l)
  | [], _ => continuous_const
  | [_], _ => continuous_const
  | p :: q :: rest, h => by
    have hpq : p.1 < q.1 := incr_head h
    have ih := continuous_pl (q :: rest) (incr_tail h)
    have : pl (p :: q :: rest) = fun x =>
        if x ≤ q.1 then p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1) else pl (q :: rest) x := by
      funext x; simp [pl]
    rw [this]
    refine Continuous.if_le (by fun_prop) ih continuous_id continuous_const fun x hx => ?_
    rw [hx, pl_head q rest (incr_tail h), div_mul_cancel₀ _ (sub_ne_zero.2 hpq.ne')]
    ring

theorem integral_affine (a b y0 y1 : ℝ) (hab : a ≠ b) :
    ∫ x in a..b, (y0 + (y1 - y0) / (b - a) * (x - a)) = (b - a) * (y0 + y1) / 2 := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rw [intervalIntegral.integral_add intervalIntegrable_const (by
      exact (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => x), integral_id, smul_eq_mul]
  field_simp
  ring

/-- **The integral of a polyline is its trapezoid sum.** -/
theorem integral_pl : ∀ (p : ℝ × ℝ) (rest : List (ℝ × ℝ)), Incr (p :: rest) →
    ∫ x in p.1..lastX (p :: rest), pl (p :: rest) x = trap (p :: rest)
  | p, [], _ => by simp [lastX, trap]
  | p, q :: rest, h => by
    have hpq : p.1 < q.1 := incr_head h
    have hc := continuous_pl _ h
    have hq := le_lastX q rest (incr_tail h)
    rw [show lastX (p :: q :: rest) = lastX (q :: rest) from rfl,
      ← intervalIntegral.integral_add_adjacent_intervals (b := q.1) (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in p.1..q.1, pl (p :: q :: rest) x =
        ∫ x in p.1..q.1, (p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hpq.le] at hx
      exact pl_cons_cons_le hx.2
    have e2 : ∫ x in q.1..lastX (q :: rest), pl (p :: q :: rest) x =
        ∫ x in q.1..lastX (q :: rest), pl (q :: rest) x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hq] at hx
      rcases hx.1.eq_or_lt with e | e
      · rw [← e, pl_cons_cons_le le_rfl, pl_head q rest (incr_tail h),
          div_mul_cancel₀ _ (sub_ne_zero.2 hpq.ne')]
        ring
      · exact pl_cons_cons_gt e
    rw [e1, e2, integral_affine _ _ _ _ hpq.ne, integral_pl q rest (incr_tail h)]
    rfl

/-- The point of the polyline above `x` lies in every convex set containing its vertices. -/
theorem mem_pl {S : Set P} (hS : Convex ℝ S) : ∀ (p : ℝ × ℝ) (rest : List (ℝ × ℝ)),
    Incr (p :: rest) → (∀ r ∈ p :: rest, (![r.1, r.2] : P) ∈ S) →
    ∀ x, p.1 ≤ x → x ≤ lastX (p :: rest) → (![x, pl (p :: rest) x] : P) ∈ S
  | p, [], _, hm, x, h1, h2 => by
    have : x = p.1 := le_antisymm h2 h1
    subst this
    exact hm p (List.mem_singleton_self _)
  | p, q :: rest, h, hm, x, h1, h2 => by
    have hpq : p.1 < q.1 := incr_head h
    by_cases hx : x ≤ q.1
    · rw [pl_cons_cons_le hx]
      set θ := (x - p.1) / (q.1 - p.1)
      have hd : 0 < q.1 - p.1 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
      have hseg := hS (hm p (by simp)) (hm q (by simp)) (sub_nonneg.2 hθ1) hθ0
        (by ring : (1 - θ) + θ = 1)
      convert hseg using 1
      funext c
      have hθ : θ * (q.1 - p.1) = x - p.1 := div_mul_cancel₀ _ hd.ne'
      fin_cases c
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -hθ
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [show (q.2 - p.2) / (q.1 - p.1) * (x - p.1) = θ * (q.2 - p.2) by
          rw [← hθ]; field_simp]
        ring
    · rw [pl_cons_cons_gt (not_le.1 hx)]
      exact mem_pl hS q rest (incr_tail h) (fun r hr => hm r (List.mem_cons_of_mem _ hr)) x
        (not_le.1 hx).le h2

/-- **Area between two polylines.** A convex set containing the vertices of a lower and an upper
polyline over the same interval has at least the area between them. -/
theorem volume_ge_trap {S : Set P} (hS : Convex ℝ S) (p q : ℝ × ℝ) (U Lw : List (ℝ × ℝ))
    (hU : Incr (p :: U)) (hL : Incr (q :: Lw)) (h1 : p.1 = q.1)
    (h2 : lastX (p :: U) = lastX (q :: Lw))
    (hmU : ∀ r ∈ p :: U, (![r.1, r.2] : P) ∈ S) (hmL : ∀ r ∈ q :: Lw, (![r.1, r.2] : P) ∈ S)
    (hle : ∀ x, p.1 ≤ x → x ≤ lastX (p :: U) → pl (q :: Lw) x ≤ pl (p :: U) x) :
    ENNReal.ofReal (trap (p :: U) - trap (q :: Lw)) ≤ volume S := by
  set a := p.1
  set b := lastX (p :: U)
  have hab : a ≤ b := le_lastX p U hU
  set f := pl (q :: Lw)
  set g := pl (p :: U)
  have hf := continuous_pl _ hL
  have hg := continuous_pl _ hU
  have hreg : volume (regionBetween f g (Icc a b)) =
      ENNReal.ofReal (∫ x in Icc a b, (g - f) x) :=
    volume_regionBetween_eq_integral (hf.integrableOn_Icc) (hg.integrableOn_Icc) measurableSet_Icc
      (fun x hx => hle x hx.1 hx.2)
  have hint : ∫ x in Icc a b, (g - f) x = trap (p :: U) - trap (q :: Lw) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      integral_pl p U hU]
    rw [show a = q.1 from h1, show b = lastX (q :: Lw) from h2, integral_pl q Lw hL]
  rw [hint] at hreg
  rw [← hreg]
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

end

end Hull.Cham
