import Perimeter

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

theorem perimeter_eq (P : SimplePolygon) :
    Cost.perimeter.measure P.polyRegion = ENNReal.ofReal
      (∑ i, dist (P.poly.vertex i) (P.poly.vertex (i+1))) := by
  have hf : frontier P.polyRegion = P.carrier := by
    rw [frontier, P.isClosed_polyRegion.closure_eq, P.interior_polyRegion_eq,
      ← P.frontier_polyInt, frontier, P.isOpen_polyInt.interior_eq]
    rfl
  letI := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0 : ℝ) < 1)
  have hd : Pairwise (Function.onFun (AEDisjoint μH[1]) P.poly.edge) := by
    intro i j hij
    exact measure_mono_null (P.poly.edges_meet i j hij)
      ((finite_singleton _).insert _ |>.measure_zero _)
  change μH[1] (frontier P.polyRegion) = _
  rw [hf, SimplePolygon.carrier, ClosedPolygon.carrier,
    measure_iUnion₀ hd (fun i => (isCompact_segment _ _).measurableSet.nullMeasurableSet),
    tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  simp only [ClosedPolygon.edge, hausdorffMeasure_segment, edist_dist]

def LengthTest (p q : Plane) (d : ℝ) :=
  0 ≤ d ∧ d^2 = (p 0 - q 0)^2 + (p 1 - q 1)^2

lemma lengthTest_iff (p q : Plane) (d : ℝ) : LengthTest p q d ↔ d = dist p q := by
  have h : dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  unfold LengthTest
  rw [← h]
  constructor
  · rintro ⟨hn, he⟩
    nlinarith [dist_nonneg (x := p) (y := q)]
  · rintro rfl
    exact ⟨dist_nonneg, rfl⟩

theorem perimeter_test (P : SimplePolygon) {L : ℝ} (hL : 0 ≤ L) :
    Cost.perimeter.measure P.polyRegion ≤ ENNReal.ofReal L ↔
      ∃ d : ZMod (P.m+3) → ℝ, (∀ i, LengthTest (P.poly.vertex i) (P.poly.vertex (i+1)) (d i)) ∧
        ∑ i, d i ≤ L := by
  rw [perimeter_eq, ENNReal.ofReal_le_ofReal_iff hL]
  simp_rw [lengthTest_iff]
  exact ⟨fun h => ⟨_, fun _ => rfl, h⟩, fun ⟨_, h, l⟩ => (funext h) ▸ l⟩

end Hull
#print axioms Hull.perimeter_test
