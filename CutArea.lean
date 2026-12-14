import Fan

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull.Cuts
variable {H : Set Plane} {o a b z : Plane}

lemma contains_fan (hc : Convex ℝ H) (ho : o ∈ H) (ha : a ∈ H) (hb : b ∈ H) :
    fan o (segment ℝ a b) ⊆ H := by
  rintro _ ⟨x,hx,hy⟩
  exact hc.segment_subset ho (hc.segment_subset ha hb hx) hy

lemma area_bound (hc : Convex ℝ H) (hv : volume H ≤ ENNReal.ofReal 6)
    (ho : o ∈ H) (ha : a ∈ H) (hb : b ∈ H) : det (a-o) (b-o) ≤ 12 := by
  have h := (measure_mono (contains_fan hc ho ha hb)).trans hv
  rw [fan_volume,ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  linarith [le_abs_self (det (a-o) (b-o))]

lemma split_bound (hc : Convex ℝ H) (hv : volume H ≤ ENNReal.ofReal 6)
    (ho : 0 ∈ H) (ha : a ∈ H) (hz : z ∈ H) (hb : b ∈ H)
    (hs : 0 < det a z) (ht : 0 ≤ det z b) : det a z + det z b ≤ 12 := by
  have sub := union_subset (contains_fan hc ho ha hz) (contains_fan hc ho hz hb)
  have h := (measure_mono sub).trans hv
  simp only [fan_segment,sub_zero,add_zero,image_id'] at h
  have hd : AEDisjoint volume (tri a z) (tri z b) := by
    refine measure_mono_null ?_ (seg_zero 0 z)
    rintro _ ⟨⟨s,t,hs',h₁,h₂,rfl⟩,u,v,_,hv',_,eq⟩
    have e : v * det z b = -s * det a z := by
      have w := congrArg (fun x => det z x) eq
      simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at w
      unfold det; linear_combination w
    have h0 : s = 0 := by
      by_contra hne
      exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (lt_of_le_of_ne hs' (Ne.symm hne))) hs).not_ge
        (e ▸ mul_nonneg hv' ht)
    exact ⟨1-t,t,by linarith,h₁,by ring,by simp [h0]⟩
  rw [measure_union₀ (compact_tri z b).measurableSet.nullMeasurableSet hd,
    tri_volume,tri_volume,← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by norm_num),abs_of_pos hs,abs_of_nonneg ht] at h
  linarith

/-- A single seam test at (1/2,1/2) suffices in the free hull case. -/
lemma free_zero {c s u v : ℝ} (unit : c^2+s^2 = 1)
    (hc : 0 ≤ c) (hs : |s| ≤ 1/1000) (hu : |u| ≤ 1/1000) (hv : |v| ≤ 1/1000)
    (h₁ : 12*c + 3*v ≤ 12) (h₂ : 12*c - 4*u*c - 4*v*s ≤ 12)
    (h₃ : 16*s ≤ 4*u - 11*v + 44*(1-c))
    (seam : c*(u-v) ≤ s*(1-u-v)) : c = 1 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg s]
  have tiny : 1-c ≤ |s|/1000 := by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hc'),mul_le_mul_of_nonneg_left hs (abs_nonneg s),
      sq_abs s]
  have prod {x y : ℝ} (hx : |x| ≤ 1/1000) : |x*y| ≤ |y|/1000 := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg y)]
  have p := abs_le.mp (prod (y := s) hu)
  have q := abs_le.mp (prod (y := s) hv)
  have r := prod (y := 1-c) hu
  have t := prod (y := 1-c) hv
  rw [abs_of_nonneg (sub_nonneg.mpr hc')] at r t
  have low : -|s|/100 ≤ u := by linarith [abs_le.mp r, abs_nonneg s]
  have high : u-v ≤ s + |s|/100 := by linarith [abs_le.mp r, abs_le.mp t, abs_nonneg s]
  have zero : s = 0 := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h] at low high tiny
      linarith
    · rw [abs_of_nonpos h] at low high tiny
      linarith
  rw [zero,abs_zero] at low high tiny
  exact ⟨by linarith,zero,by linarith,by linarith⟩

end Hull.Cuts
#print axioms Hull.Cuts.free_zero
