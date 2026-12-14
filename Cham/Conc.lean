import Cham.SlabW

/-!
# Area below a concave polyline

The completeness of the area reduction bounds the area of the convex hull from above: the hull
lies in the region between the bottom of the base and a concave polyline through the wall tops
and the tips. A concave polyline lies below the line of each of its segments, so the region below
it is cut out by these lines, and its area is the trapezoid sum.
-/

namespace Hull.Cham

open Set MeasureTheory

noncomputable section

/-- The line through `p` and `q`, at `x`. -/
def lin2 (p q : ℝ × ℝ) (x : ℝ) : ℝ := p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1)

/-- The slope of the segment `p q`. -/
def sl (p q : ℝ × ℝ) : ℝ := (q.2 - p.2) / (q.1 - p.1)

/-- The consecutive segments of a polyline. -/
def segs : List (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ))
  | p :: q :: t => (p, q) :: segs (q :: t)
  | _ => []

/-- The slopes of the consecutive segments. -/
def sls (L : List (ℝ × ℝ)) : List ℝ := (segs L).map fun e => sl e.1 e.2

/-- A concave polyline: nonincreasing slopes. -/
def Conc (L : List (ℝ × ℝ)) : Prop := List.Pairwise (· ≥ ·) (sls L)

theorem segs_append (p : ℝ × ℝ) (t : List (ℝ × ℝ)) :
    ∀ A : List (ℝ × ℝ), segs (A ++ p :: t) = segs (A ++ [p]) ++ segs (p :: t)
  | [] => by simp [segs]
  | [a] => by simp [segs]
  | a :: b :: A => by
    have ih := segs_append p t (b :: A)
    simp only [List.cons_append] at ih ⊢
    rw [segs, ih, segs]
    rfl

theorem sls_append (p : ℝ × ℝ) (t : List (ℝ × ℝ)) (A : List (ℝ × ℝ)) :
    sls (A ++ p :: t) = sls (A ++ [p]) ++ sls (p :: t) := by
  unfold sls; rw [segs_append, List.map_append]

theorem lin2_left (p q : ℝ × ℝ) : lin2 p q p.1 = p.2 := by unfold lin2; ring

theorem lin2_right {p q : ℝ × ℝ} (h : p.1 < q.1) : lin2 p q q.1 = q.2 := by
  unfold lin2; rw [div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]; ring

theorem lin2_eq_sl (p q : ℝ × ℝ) (x : ℝ) : lin2 p q x = p.2 + sl p q * (x - p.1) := rfl

/-- On the right of `q`, slopes at most `m` keep the polyline below the line of slope `m`
through `q`. -/
theorem below_right (m : ℝ) : ∀ (q : ℝ × ℝ) (B : List (ℝ × ℝ)), Incr (q :: B) →
    (∀ s ∈ sls (q :: B), s ≤ m) → ∀ v ∈ q :: B, v.2 ≤ q.2 + m * (v.1 - q.1)
  | q, [], _, _, v, hv => by
    rw [List.mem_singleton] at hv; subst hv; simp
  | q, r :: B, h, hs, v, hv => by
    have hqr : q.1 < r.1 := incr_head h
    have h1 : sl q r ≤ m := hs _ (by simp [sls, segs])
    have h2 : ∀ s ∈ sls (r :: B), s ≤ m := fun s hs' => hs s (by
      simp only [sls, segs, List.map_cons, List.mem_cons] at hs' ⊢; exact Or.inr hs')
    have hr : r.2 = q.2 + sl q r * (r.1 - q.1) := by
      unfold sl; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hqr.ne')]; ring
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have ih := below_right m r B (incr_tail h) h2 v hv
      have : sl q r * (r.1 - q.1) ≤ m * (r.1 - q.1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith

/-- On the left of `p`, slopes at least `m` keep the polyline below the line of slope `m`
through `p`. -/
theorem below_left (m : ℝ) (p : ℝ × ℝ) : ∀ A : List (ℝ × ℝ), Incr (A ++ [p]) →
    (∀ s ∈ sls (A ++ [p]), m ≤ s) → ∀ v ∈ A ++ [p], v.2 ≤ p.2 + m * (v.1 - p.1)
  | [], _, _, v, hv => by
    rw [List.nil_append, List.mem_singleton] at hv; subst hv; simp
  | a :: A, h, hs, v, hv => by
    obtain ⟨b, t, hbt⟩ : ∃ b t, A ++ [p] = b :: t := by
      cases A with
      | nil => exact ⟨p, [], rfl⟩
      | cons b A => exact ⟨b, A ++ [p], rfl⟩
    have h' : Incr (a :: b :: t) := by rw [← hbt]; exact h
    have hab : a.1 < b.1 := incr_head h'
    have h1 : m ≤ sl a b := hs _ (by
      rw [List.cons_append, hbt]; simp [sls, segs])
    have h2 : ∀ s ∈ sls (A ++ [p]), m ≤ s := fun s hs' => hs s (by
      rw [List.cons_append, hbt]; rw [hbt] at hs'
      simp only [sls, segs, List.map_cons, List.mem_cons] at hs' ⊢; exact Or.inr hs')
    have ih := below_left m p A (by rw [hbt]; exact incr_tail h') h2
    rw [List.cons_append, List.mem_cons] at hv
    rcases hv with rfl | hv
    · have hb := ih b (by rw [hbt]; exact List.mem_cons_self)
      have hb' : b.2 = v.2 + sl v b * (b.1 - v.1) := by
        unfold sl; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]; ring
      have : m * (b.1 - v.1) ≤ sl v b * (b.1 - v.1) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
    · exact ih v hv

/-- **A concave polyline lies below the line of each of its segments.** -/
theorem below_seg {L : List (ℝ × ℝ)} (hI : Incr L) (hC : Conc L) {e : (ℝ × ℝ) × (ℝ × ℝ)}
    (he : e ∈ segs L) : ∀ v ∈ L, v.2 ≤ lin2 e.1 e.2 v.1 := by
  -- split the polyline at the segment
  obtain ⟨A, B, hL⟩ : ∃ A B, L = A ++ e.1 :: e.2 :: B := by
    clear hI hC
    induction L with
    | nil => simp [segs] at he
    | cons a L ih =>
      cases L with
      | nil => simp [segs] at he
      | cons b L =>
        simp only [segs, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨[], L, rfl⟩
        · obtain ⟨A, B, h⟩ := ih he
          exact ⟨a :: A, B, by rw [h]; rfl⟩
  obtain ⟨p, q⟩ := e
  dsimp only at hL ⊢
  subst hL
  have hsl := sls_append p (q :: B) A
  have hsl2 : sls (p :: q :: B) = sl p q :: sls (q :: B) := rfl
  unfold Conc at hC
  rw [hsl, hsl2, List.pairwise_append, List.pairwise_cons] at hC
  obtain ⟨-, ⟨hq, -⟩, hAq⟩ := hC
  have hIp : Incr (p :: q :: B) := by
    have := hI
    clear hI he hsl hAq hq
    induction A with
    | nil => exact this
    | cons a A ih => exact ih (incr_tail this)
  have hpq : p.1 < q.1 := incr_head hIp
  have hIA : Incr (A ++ [p]) := by
    have := hI
    clear hI hsl hAq he hq hIp
    induction A with
    | nil => exact List.isChain_singleton _
    | cons a A ih =>
      cases A with
      | nil => exact List.IsChain.cons_cons (incr_head this) (List.isChain_singleton _)
      | cons b A =>
        exact List.IsChain.cons_cons (incr_head this) (ih (incr_tail this))
  intro v hv
  rw [List.mem_append] at hv
  rw [lin2_eq_sl]
  rcases hv with hv | hv
  · exact below_left (sl p q) p A hIA (fun s hs => hAq s hs _ List.mem_cons_self) v
      (List.mem_append_left _ hv)
  · rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have h := below_right (sl p q) q B (incr_tail hIp) (fun s hs => hq s hs) v hv
      have hq2 : q.2 = p.2 + sl p q * (q.1 - p.1) := by
        unfold sl; rw [div_mul_cancel₀ _ (sub_ne_zero.2 hpq.ne')]; ring
      linarith

/-- An affine function above the vertices is above the polyline. -/
theorem pl_le_aff (m c : ℝ) : ∀ (p : ℝ × ℝ) (rest : List (ℝ × ℝ)), Incr (p :: rest) →
    (∀ v ∈ p :: rest, v.2 ≤ m * v.1 + c) →
    ∀ x, p.1 ≤ x → x ≤ lastX (p :: rest) → pl (p :: rest) x ≤ m * x + c
  | p, [], _, hv, x, h1, h2 => by
    have : x = p.1 := le_antisymm h2 h1
    subst this
    exact hv p (List.mem_singleton_self _)
  | p, q :: rest, h, hv, x, h1, h2 => by
    have hpq : p.1 < q.1 := incr_head h
    by_cases hx : x ≤ q.1
    · rw [pl_cons_cons_le hx]
      have hp := hv p (by simp)
      have hq := hv q (by simp)
      set θ := (x - p.1) / (q.1 - p.1)
      have hd : 0 < q.1 - p.1 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
      have hθ : θ * (q.1 - p.1) = x - p.1 := div_mul_cancel₀ _ hd.ne'
      have e : p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1) = (1 - θ) * p.2 + θ * q.2 := by
        rw [← hθ]; field_simp; ring
      rw [e]
      have : (1 - θ) * p.2 + θ * q.2 ≤ (1 - θ) * (m * p.1 + c) + θ * (m * q.1 + c) := by
        nlinarith
      have e2 : (1 - θ) * (m * p.1 + c) + θ * (m * q.1 + c) = m * x + c := by
        linear_combination m * hθ
      linarith
    · rw [pl_cons_cons_gt (not_le.1 hx)]
      exact pl_le_aff m c q rest (incr_tail h) (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) x
        (not_le.1 hx).le h2

/-- An affine function below the vertices is below the polyline. -/
theorem aff_le_pl (m c : ℝ) : ∀ (p : ℝ × ℝ) (rest : List (ℝ × ℝ)), Incr (p :: rest) →
    (∀ v ∈ p :: rest, m * v.1 + c ≤ v.2) →
    ∀ x, p.1 ≤ x → x ≤ lastX (p :: rest) → m * x + c ≤ pl (p :: rest) x
  | p, [], _, hv, x, h1, h2 => by
    have : x = p.1 := le_antisymm h2 h1
    subst this
    exact hv p (List.mem_singleton_self _)
  | p, q :: rest, h, hv, x, h1, h2 => by
    have hpq : p.1 < q.1 := incr_head h
    by_cases hx : x ≤ q.1
    · rw [pl_cons_cons_le hx]
      have hp := hv p (by simp)
      have hq := hv q (by simp)
      set θ := (x - p.1) / (q.1 - p.1)
      have hd : 0 < q.1 - p.1 := by linarith
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ1 : θ ≤ 1 := (div_le_one hd).2 (by linarith)
      have hθ : θ * (q.1 - p.1) = x - p.1 := div_mul_cancel₀ _ hd.ne'
      have e : p.2 + (q.2 - p.2) / (q.1 - p.1) * (x - p.1) = (1 - θ) * p.2 + θ * q.2 := by
        rw [← hθ]; field_simp; ring
      rw [e]
      have : (1 - θ) * (m * p.1 + c) + θ * (m * q.1 + c) ≤ (1 - θ) * p.2 + θ * q.2 := by
        nlinarith
      have e2 : (1 - θ) * (m * p.1 + c) + θ * (m * q.1 + c) = m * x + c := by
        linear_combination m * hθ
      linarith
    · rw [pl_cons_cons_gt (not_le.1 hx)]
      exact aff_le_pl m c q rest (incr_tail h) (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) x
        (not_le.1 hx).le h2

/-- The polyline is, over each point, the line of one of its segments. -/
theorem pl_eq_seg : ∀ (p q : ℝ × ℝ) (rest : List (ℝ × ℝ)), Incr (p :: q :: rest) →
    ∀ x, x ≤ lastX (p :: q :: rest) → ∃ e ∈ segs (p :: q :: rest), pl (p :: q :: rest) x = lin2 e.1 e.2 x
  | p, q, [], _, x, _ => by
    refine ⟨(p, q), by simp [segs], ?_⟩
    by_cases hx : x ≤ q.1
    · rw [pl_cons_cons_le hx]; rfl
    · have : x ≤ q.1 := by simpa [lastX] using ‹x ≤ lastX [p, q]›
      exact absurd this hx
  | p, q, r :: rest, h, x, hx => by
    by_cases hq : x ≤ q.1
    · exact ⟨(p, q), by simp [segs], by rw [pl_cons_cons_le hq]; rfl⟩
    · rw [pl_cons_cons_gt (not_le.1 hq)]
      obtain ⟨e, he, h'⟩ := pl_eq_seg q r rest (incr_tail h) x hx
      exact ⟨e, show e ∈ (p, q) :: segs (q :: r :: rest) from List.mem_cons_of_mem _ he, h'⟩

/-! ## The volume of a closed region between two graphs -/

theorem volume_region_cc {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ∫⁻ x in s, ENNReal.ofReal (g x - f x) := by
  classical
  have hm := measurableSet_region_between_cc hf hg hs
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have h : (fun x => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)})) =
      s.indicator fun x => ENNReal.ofReal (g x - f x) := by
    funext x
    rw [indicator_apply]
    split_ifs with hx
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = Icc (f x) (g x) := by
        ext y; simp [hx]
      rw [this, Real.volume_Icc]
    · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = ∅ := by
        ext y; simp [hx]
      rw [this, measure_empty]
  rw [h, lintegral_indicator hs]

/-- **The area of a set between two polylines.** -/
theorem volume_le_trap {K : Set P} (p q : ℝ × ℝ) (U Lw : List (ℝ × ℝ))
    (hU : Incr (p :: U)) (hL : Incr (q :: Lw)) (h1 : p.1 = q.1)
    (h2 : lastX (p :: U) = lastX (q :: Lw))
    (hle : ∀ x, p.1 ≤ x → x ≤ lastX (p :: U) → pl (q :: Lw) x ≤ pl (p :: U) x)
    (hK : ∀ y ∈ K, p.1 ≤ y 0 ∧ y 0 ≤ lastX (p :: U) ∧ pl (q :: Lw) (y 0) ≤ y 1 ∧
      y 1 ≤ pl (p :: U) (y 0)) :
    volume K ≤ ENNReal.ofReal (trap (p :: U) - trap (q :: Lw)) := by
  set a := p.1
  set b := lastX (p :: U)
  have hab : a ≤ b := le_lastX p U hU
  set f := pl (q :: Lw)
  set g := pl (p :: U)
  have hf := continuous_pl _ hL
  have hg := continuous_pl _ hU
  set R := {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (f z.1) (g z.1)}
  have hmeas : MeasurableSet R :=
    measurableSet_region_between_cc hf.measurable hg.measurable measurableSet_Icc
  have hsub : K ⊆ (MeasurableEquiv.finTwoArrow : P ≃ᵐ ℝ × ℝ) ⁻¹' R := by
    intro y hy
    obtain ⟨k1, k2, k3, k4⟩ := hK y hy
    simp only [R, mem_preimage, mem_setOf_eq, MeasurableEquiv.finTwoArrow_apply, mem_Icc]
    exact ⟨⟨k1, k2⟩, k3, k4⟩
  refine (measure_mono hsub).trans ?_
  rw [(volume_preserving_finTwoArrow ℝ).measure_preimage hmeas.nullMeasurableSet,
    volume_region_cc hf.measurable hg.measurable measurableSet_Icc]
  have hint : IntegrableOn (fun x => g x - f x) (Icc a b) :=
    (hg.sub hf).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx =>
      sub_nonneg.2 (hle x hx.1 hx.2)))]
  apply le_of_eq
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    integral_pl p U hU]
  rw [show a = q.1 from h1, show b = lastX (q :: Lw) from h2, integral_pl q Lw hL]

/-! ## The region below all segment lines -/

/-- Below the line of every segment of `U`. -/
def Up (U : List (ℝ × ℝ)) (x y : ℝ) : Prop := ∀ e ∈ segs U, y ≤ lin2 e.1 e.2 x

theorem lin2_aff (p q : ℝ × ℝ) (x : ℝ) : lin2 p q x = sl p q * x + (p.2 - sl p q * p.1) := by
  unfold lin2 sl; ring

theorem up_mono {U : List (ℝ × ℝ)} {x y y' : ℝ} (h : Up U x y) (hy : y' ≤ y) : Up U x y' :=
  fun e he => hy.trans (h e he)

theorem up_mem {U : List (ℝ × ℝ)} (hI : Incr U) (hC : Conc U) {v : ℝ × ℝ} (hv : v ∈ U) :
    Up U v.1 v.2 := fun _ he => below_seg hI hC he v hv

/-- **Below the chord of two points below the lines.** -/
theorem up_chord {U : List (ℝ × ℝ)} {a b : ℝ × ℝ} (ha : Up U a.1 a.2) (hb : Up U b.1 b.2)
    (hab : a.1 < b.1) {x y : ℝ} (h1 : a.1 ≤ x) (h2 : x ≤ b.1) (hy : y ≤ lin2 a b x) :
    Up U x y := by
  intro e he
  have A := ha e he
  have B := hb e he
  rw [lin2_aff] at A B ⊢
  set m := sl e.1 e.2
  set c := e.1.2 - m * e.1.1
  have hd : 0 < b.1 - a.1 := by linarith
  have hd' : b.1 - a.1 ≠ 0 := hd.ne'
  set t := (x - a.1) / (b.1 - a.1) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hd]; linarith
  have e1 : lin2 a b x = (1 - t) * a.2 + t * b.2 := by
    unfold lin2; rw [ht]; field_simp; ring
  have e2 : m * x + c = (1 - t) * (m * a.1 + c) + t * (m * b.1 + c) := by
    rw [ht]; field_simp; ring
  rw [e1] at hy
  rw [e2]
  have := mul_le_mul_of_nonneg_left A (by linarith : (0 : ℝ) ≤ 1 - t)
  have := mul_le_mul_of_nonneg_left B t0
  linarith

/-- The region between the lines of `Lo` and of `U`, over `[xl, xr]`. -/
def KS (U Lo : List (ℝ × ℝ)) (xl xr : ℝ) : Set P :=
  {p | xl ≤ p 0 ∧ p 0 ≤ xr ∧ (∀ e ∈ segs Lo, lin2 e.1 e.2 (p 0) ≤ p 1) ∧ Up U (p 0) (p 1)}

theorem lin2_comb (e : (ℝ × ℝ) × (ℝ × ℝ)) {a b : ℝ} (hab : a + b = 1) (x y : ℝ) :
    lin2 e.1 e.2 (a * x + b * y) = a * lin2 e.1 e.2 x + b * lin2 e.1 e.2 y := by
  rw [lin2_aff, lin2_aff, lin2_aff]
  have : b = 1 - a := by linarith
  subst this; ring

theorem KS_convex (U Lo : List (ℝ × ℝ)) (xl xr : ℝ) : Convex ℝ (KS U Lo xl xr) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨p1, p2, p3, p4⟩ := hp
  obtain ⟨q1, q2, q3, q4⟩ := hq
  have e0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := by simp
  have e1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  have k : ∀ z : ℝ, a * z + b * z = z := fun z => by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [e0]
    have := mul_le_mul_of_nonneg_left p1 ha
    have := mul_le_mul_of_nonneg_left q1 hb
    have := k xl
    linarith
  · rw [e0]
    have := mul_le_mul_of_nonneg_left p2 ha
    have := mul_le_mul_of_nonneg_left q2 hb
    have := k xr
    linarith
  · rw [e0, e1, lin2_comb e hab]
    have := mul_le_mul_of_nonneg_left (p3 e he) ha
    have := mul_le_mul_of_nonneg_left (q3 e he) hb
    linarith
  · rw [e0, e1, lin2_comb e hab]
    have := mul_le_mul_of_nonneg_left (p4 e he) ha
    have := mul_le_mul_of_nonneg_left (q4 e he) hb
    linarith

/-- **The area of the region.** -/
theorem volume_KS (p q : ℝ × ℝ) (U Lw : List (ℝ × ℝ)) (hU : Incr (p :: U)) (hL : Incr (q :: Lw))
    (hU0 : U ≠ []) (hL0 : Lw ≠ []) (h1 : p.1 = q.1) (h2 : lastX (p :: U) = lastX (q :: Lw))
    (hle : ∀ x, p.1 ≤ x → x ≤ lastX (p :: U) → pl (q :: Lw) x ≤ pl (p :: U) x) :
    volume (KS (p :: U) (q :: Lw) p.1 (lastX (p :: U))) ≤
      ENNReal.ofReal (trap (p :: U) - trap (q :: Lw)) := by
  refine volume_le_trap p q U Lw hU hL h1 h2 hle fun y hy => ?_
  obtain ⟨y1, y2, y3, y4⟩ := hy
  refine ⟨y1, y2, ?_, ?_⟩
  · obtain ⟨q', Lw', rfl⟩ := List.exists_cons_of_ne_nil hL0
    obtain ⟨e, he, heq⟩ := pl_eq_seg q q' Lw' hL (y 0) (by rw [← h2]; exact y2)
    rw [heq]; exact y3 e he
  · obtain ⟨p', U', rfl⟩ := List.exists_cons_of_ne_nil hU0
    obtain ⟨e, he, heq⟩ := pl_eq_seg p p' U' hU (y 0) y2
    rw [heq]; exact y4 e he

/-! ## Concavity near a parabola -/

/-- Points near the parabola `c + τ x (W - x)`. -/
def NearP (τ W c ε : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  ∀ p ∈ L, |p.2 - (c + τ * p.1 * (W - p.1))| ≤ ε

/-- Abscissae at least `1/2` apart. -/
def Gap (L : List (ℝ × ℝ)) : Prop := List.IsChain (fun p q : ℝ × ℝ => p.1 + 1 / 2 ≤ q.1) L

theorem sl_near {τ W c ε : ℝ} {a b : ℝ × ℝ} (hab : a.1 + 1 / 2 ≤ b.1)
    (ha : |a.2 - (c + τ * a.1 * (W - a.1))| ≤ ε) (hb : |b.2 - (c + τ * b.1 * (W - b.1))| ≤ ε) :
    |sl a b - τ * (W - a.1 - b.1)| ≤ 4 * ε := by
  have hd : 0 < b.1 - a.1 := by linarith
  have hd' : b.1 - a.1 ≠ 0 := hd.ne'
  have e : sl a b - τ * (W - a.1 - b.1) =
      ((b.2 - (c + τ * b.1 * (W - b.1))) - (a.2 - (c + τ * a.1 * (W - a.1)))) / (b.1 - a.1) := by
    unfold sl; field_simp; ring
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have := abs_sub (b.2 - (c + τ * b.1 * (W - b.1))) (a.2 - (c + τ * a.1 * (W - a.1)))
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  nlinarith

theorem segs_mem {L : List (ℝ × ℝ)} {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ segs L) :
    e.1 ∈ L ∧ e.2 ∈ L := by
  induction L with
  | nil => simp [segs] at he
  | cons a L ih =>
    cases L with
    | nil => simp [segs] at he
    | cons b L =>
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem segs_rel {R : ℝ × ℝ → ℝ × ℝ → Prop} {L : List (ℝ × ℝ)} (hL : List.IsChain R L)
    {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ segs L) : R e.1 e.2 := by
  induction L with
  | nil => simp [segs] at he
  | cons a L ih =>
    cases L with
    | nil => simp [segs] at he
    | cons b L =>
      rcases List.mem_cons.1 he with rfl | he
      · exact (List.isChain_cons_cons.1 hL).1
      · exact ih (List.isChain_cons_cons.1 hL).2 he

/-- **Points near a parabola, at least `1/2` apart, form a concave polyline.** -/
theorem conc_near {τ W c ε : ℝ} (hτ : 0 ≤ τ) (hε : 8 * ε ≤ τ) :
    ∀ L : List (ℝ × ℝ), Gap L → NearP τ W c ε L → List.IsChain (· ≥ ·) (sls L)
  | [], _, _ => by simp [sls, segs]
  | [_], _, _ => by simp [sls, segs]
  | [_, _], _, _ => by simp [sls, segs]
  | a :: b :: d :: rest, hG, hN => by
    have hab : a.1 + 1 / 2 ≤ b.1 := (List.isChain_cons_cons.1 hG).1
    have hG' : Gap (b :: d :: rest) := (List.isChain_cons_cons.1 hG).2
    have hbd : b.1 + 1 / 2 ≤ d.1 := (List.isChain_cons_cons.1 hG').1
    have hN' : NearP τ W c ε (b :: d :: rest) := fun p hp => hN p (List.mem_cons_of_mem _ hp)
    have ih := conc_near hτ hε (b :: d :: rest) hG' hN'
    have s1 := abs_le.1 (sl_near hab (hN a List.mem_cons_self)
      (hN b (List.mem_cons_of_mem _ List.mem_cons_self)))
    have s2 := abs_le.1 (sl_near hbd (hN b (List.mem_cons_of_mem _ List.mem_cons_self))
      (hN d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hm : τ * 1 ≤ τ * (d.1 - a.1) := mul_le_mul_of_nonneg_left (by linarith) hτ
    show List.IsChain (· ≥ ·) (sl a b :: sls (b :: d :: rest))
    exact List.isChain_cons_cons.2 ⟨by show sl a b ≥ sl b d; linarith, ih⟩

/-- **Two outer points** of slopes beyond those of a concave polyline keep it concave. -/
theorem conc_ends {A Z m0 mz : ℝ × ℝ} {C : List (ℝ × ℝ)} {lo hi : ℝ}
    (hM : List.IsChain (· ≥ ·) (sls (m0 :: C ++ [mz])))
    (hb : ∀ s ∈ sls (m0 :: C ++ [mz]), lo ≤ s ∧ s ≤ hi)
    (hA : hi ≤ sl A m0) (hZ : sl mz Z ≤ lo) (hAZ : sl mz Z ≤ sl A m0) :
    Conc (A :: m0 :: (C ++ [mz, Z])) := by
  have e : sls (A :: m0 :: (C ++ [mz, Z])) = sl A m0 :: (sls (m0 :: C ++ [mz]) ++ [sl mz Z]) := by
    have := sls_append mz [Z] (m0 :: C)
    show sl A m0 :: sls ((m0 :: C) ++ mz :: [Z]) = _
    rw [this]; rfl
  unfold Conc
  rw [e, List.pairwise_cons, List.pairwise_append]
  refine ⟨fun s hs => ?_, ⟨List.isChain_iff_pairwise.1 hM, List.pairwise_singleton _ _,
    fun s hs t ht => ?_⟩⟩
  · rcases List.mem_append.1 hs with hs | hs
    · exact (hb s hs).2.trans hA
    · rw [List.mem_singleton] at hs; subst hs; exact hAZ
  · rw [List.mem_singleton] at ht; subst ht; exact hZ.trans (hb s hs).1

end

end Hull.Cham
