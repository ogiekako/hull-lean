import Cham.Balls
import Area

/-!
# From the plane of the problem to the coordinates of the lock

Under translations, disjoint interiors of the placed polygons and the area of their hull are the
same statements for the vertex lists in `P = Fin 2 → ℝ`.
-/

namespace Hull.Cham

open ConnLean Schoenflies MeasureTheory Set

theorem planeSet_interior (K : Set P) : interior (planeSet K) = planeSet (interior K) :=
  (toP.toHomeomorph.preimage_interior K).symm

theorem interior_shift (K : Set P) (t : P) : interior (Shift K t) = Shift (interior K) t := by
  rw [shift_eq, shift_eq]
  exact ((Homeomorph.addRight (-t)).preimage_interior K).symm

theorem disjoint_planeSet {A B : Set P} : Disjoint (planeSet A) (planeSet B) ↔ Disjoint A B := by
  constructor
  · intro h
    rw [Set.disjoint_left] at h ⊢
    intro x hA hB
    refine h (a := toP.symm x) ?_ ?_
    · show toP (toP.symm x) ∈ A; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hA
    · show toP (toP.symm x) ∈ B; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hB
  · intro h; exact h.preimage _

theorem apply_translation {M : PlaneRigidMotion} (h : M.rot 0 = 1 ∧ M.rot 1 = 0) (x : Plane) :
    M.apply x = x + M.trans := by
  unfold PlaneRigidMotion.apply PlaneRigidMotion.rotApply
  rw [h.1, h.2]
  congr 1
  ext c; fin_cases c <;> simp

theorem image_planeSet {M : PlaneRigidMotion} (h : M.rot 0 = 1 ∧ M.rot 1 = 0) (K : Set P) :
    M.apply '' planeSet K = planeSet (Shift K (toP M.trans)) := by
  ext y
  simp only [mem_image, planeSet, mem_preimage, Shift, mem_setOf_eq, apply_translation h]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hy; exact ⟨y - M.trans, by simpa using hy, by abel⟩

theorem poly_interior (V : VL) : V.poly.interior = planeSet (interior V.set) := by
  rw [RatSimplePolygon.interior, ← V.poly.toSimplePolygon.interior_polyRegion_eq,
    ← planeSet_interior]
  congr 1
  exact V.region

/-- The placed interior of a vertex list under a translation. -/
theorem image_interior {M : PlaneRigidMotion} (h : M.rot 0 = 1 ∧ M.rot 1 = 0) (V : VL) :
    M.apply '' V.poly.interior = planeSet (interior (Shift V.set (toP M.trans))) := by
  rw [poly_interior, image_planeSet h, interior_shift]

theorem image_region {M : PlaneRigidMotion} (h : M.rot 0 = 1 ∧ M.rot 1 = 0) (V : VL) :
    M.apply '' V.poly.region = planeSet (Shift V.set (toP M.trans)) := by
  rw [V.region, image_planeSet h]

theorem convexHull_planeSet (S : Set P) : convexHull ℝ (planeSet S) = planeSet (convexHull ℝ S) := by
  have := toP.toLinearEquiv.symm.image_convexHull S
  simp only [planeSet]
  rw [← toP.image_symm_eq_preimage, ← toP.image_symm_eq_preimage]
  exact this.symm

theorem volume_planeSet {S : Set P} (hS : NullMeasurableSet S) : volume (planeSet S) = volume S :=
  (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS

/-- **Yes-instances in coordinates.** -/
theorem yes_coords {d : ConnInstance} {V : Fin d.n → VL} (hV : ∀ i, d.pieces i = (V i).poly)
    {m : Moves d} (ht : ∀ i, (m i).rot 0 = 1 ∧ (m i).rot 1 = 0) (hp : Packing d m) {B : ℝ}
    (hb : volume (body d m) ≤ ENNReal.ofReal B) :
    (∀ i j, i ≠ j → Disjoint (interior (Shift (V i).set (toP (m i).trans)))
      (interior (Shift (V j).set (toP (m j).trans)))) ∧
    volume (convexHull ℝ (⋃ i, Shift (V i).set (toP (m i).trans))) ≤ ENNReal.ofReal B := by
  constructor
  · intro i j hij
    have := hp i j hij
    rw [hV i, hV j, image_interior (ht i), image_interior (ht j)] at this
    exact disjoint_planeSet.1 this
  · have e : body d m = planeSet (convexHull ℝ (⋃ i, Shift (V i).set (toP (m i).trans))) := by
      unfold body
      simp_rw [hV, image_region (ht _)]
      rw [← convexHull_planeSet]
      congr 1
      simp [planeSet, preimage_iUnion]
    rwa [e, volume_planeSet ((convex_convexHull ℝ _).nullMeasurableSet (μ := volume))] at hb

end Hull.Cham
