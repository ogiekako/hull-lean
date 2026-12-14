import ConnLean.Section6Convex
import ConnLean.Section6TM
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open ConnLean Schoenflies MeasureTheory Set
noncomputable section
namespace Hull

inductive Motion | translation | rigid
inductive Cost | area | perimeter
inductive Family | convex | simple

def Family.allows : Family → RatSimplePolygon → Prop
  | .convex => fun P => Convex ℝ P.region
  | .simple => fun _ => True

structure Input (f : Family) where
  data : ConnInstance
  valid : ∀ i, f.allows (data.pieces i)
  budget : ℚ

variable {f : Family}

def encode (x : Input f) := encodeConn x.data ++ encRat x.budget

def Motion.allows : Motion → PlaneRigidMotion → Prop
  | .translation => fun m => m.rot 0 = 1 ∧ m.rot 1 = 0
  | .rigid => fun _ => True

abbrev Moves (d : ConnInstance) := Fin d.n → PlaneRigidMotion

def Packing (d : ConnInstance) (m : Moves d) : Prop :=
  ∀ i j, i ≠ j → Disjoint ((m i).apply '' (d.pieces i).interior)
    ((m j).apply '' (d.pieces j).interior)

def body (d : ConnInstance) (m : Moves d) :=
  convexHull ℝ (⋃ i, (m i).apply '' (d.pieces i).region)

def Cost.measure : Cost → Set Plane → ENNReal
  | .area => volume
  | .perimeter => fun K => μH[1] (frontier K)

def Yes (r : Motion) (c : Cost) (x : Input f) : Prop :=
  0 ≤ x.budget ∧ ∃ m : Moves x.data, (∀ i, r.allows (m i)) ∧ Packing x.data m ∧
    c.measure (body x.data m) ≤ ENNReal.ofReal x.budget

def placed (d : ConnInstance) (m : Moves d) (i : Fin d.n) :=
  (m i).mapSimplePolygon (d.pieces i).toSimplePolygon

theorem body_vertices (d : ConnInstance) (m : Moves d) :
    body d m = convexHull ℝ (⋃ i, (placed d m i).vertices) := by
  have he : ∀ i, (m i).apply '' (d.pieces i).region = (placed d m i).polyRegion :=
    fun i => ((m i).polyRegion_mapSimplePolygon _).symm
  unfold body
  simp_rw [he]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    exact iUnion_subset fun i => (polyRegion_subset_convexHull_vertices _).trans
      (convexHull_mono (subset_iUnion (fun j => (placed d m j).vertices) i))
  · apply convexHull_mono
    apply iUnion_mono
    intro i
    rintro _ ⟨k, rfl⟩
    apply (placed d m i).carrier_subset_polyRegion
    exact mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩

/-- Scale only the translations to match the integral triangulation. -/
def scaled (d : ConnInstance) (m : Moves d) (i : Fin d.n) : PlaneRigidMotion :=
  ⟨(m i).rot, (m i).rot_unit, (commonDenom d : ℝ) • (m i).trans⟩

theorem packing_triangles (d : ConnInstance) (m : Moves d) :
    Packing d m ↔ InteriorDisjoint (normalizeConn d) (rigidMotionsToPlacement (scaled d m)) := by
  let D := commonDenom d
  have hp : 0 < D := commonDenom_pos d
  let Q := fun i => orientedScaledClosedPoly hp (d.pieces i)
  have spec := fun i => orientedScaledClosedPoly_spec hp (d.pieces i) (vert_den_dvd_commonDenom d i)
  have tri := fun i => triangulateVerts_spec _ (Q i) _ (spec i).1
  let g : Plane → Plane := fun p => (D : ℝ) • p
  have hg : Function.Injective g := smul_right_injective Plane (by positivity : (D : ℝ) ≠ 0)
  have eq (i : Fin d.n) : (scaled d m i).apply '' inside (Q i).carrier =
      g '' ((m i).apply '' (d.pieces i).interior) := by
    rw [show inside (Q i).carrier = _ from (spec i).2.2.1,
      RatSimplePolygon.interior_scale, image_image, image_image]
    congr 1
    funext p
    simp [scaled, PlaneRigidMotion.apply, PlaneRigidMotion.rotApply_smul, g, D, smul_add]
    rfl
  unfold Packing InteriorDisjoint
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  exact (disjoint_image_iff hg).symm.trans (by
    rw [← eq i, ← eq j]
    exact (interiorDisjoint_pair_iff (Q i) (Q j) _ _ (tri i).2.2.2.1 (tri i).2.2.2.2
      (tri j).2.2.2.1 (tri j).2.2.2.2 (scaled d m i) (scaled d m j)).symm)

def Separated (d : NormalizedConnInstance) (p : Placement d.n) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ (d.pieces i).triangles, ∀ b ∈ (d.pieces j).triangles,
    (∃ k, SideSeparates a (p.t i) (p.R i) k b (p.t j) (p.R j)) ∨
    (∃ k, SideSeparates b (p.t j) (p.R j) k a (p.t i) (p.R i))

theorem separated_iff (d : NormalizedConnInstance) (p : Placement d.n) :
    InteriorDisjoint d p ↔ Separated d p := by
  unfold InteriorDisjoint Separated
  simp_rw [triangles_disjoint_iff_separated _ _ _ _ _ _ (p.R_unit _) (p.R_unit _)]

theorem witness (r : Motion) (c : Cost) (x : Input f) :
    Yes r c x ↔ 0 ≤ x.budget ∧ ∃ m : Moves x.data, (∀ i, r.allows (m i)) ∧
      Separated (normalizeConn x.data) (rigidMotionsToPlacement (scaled x.data m)) ∧
      c.measure (convexHull ℝ (⋃ i, (placed x.data m i).vertices)) ≤ ENNReal.ofReal x.budget := by
  unfold Yes
  simp_rw [packing_triangles, separated_iff, body_vertices]

end Hull
#print axioms Hull.witness
