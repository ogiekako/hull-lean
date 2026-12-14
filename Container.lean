import Area
import Perimeter

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

abbrev Index (d : ConnInstance) := (i : Fin d.n) × ZMod ((d.pieces i).m + 3)

def points (d : ConnInstance) (m : Moves d) (j : Index d) : Plane :=
  (m j.1).apply ((d.pieces j.1).poly.vertex j.2)

lemma points_range (d : ConnInstance) (m : Moves d) :
    range (points d m) = ⋃ i, (placed d m i).vertices := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨i,k⟩, rfl⟩
    exact ⟨i, k, rfl⟩
  · rintro ⟨i,k,rfl⟩
    exact ⟨⟨i,k⟩, rfl⟩

theorem body_mono (c : Cost) (d : ConnInstance) (m : Moves d) {H : Set Plane}
    (hc : IsCompact H) (sub : body d m ⊆ H) : c.measure (body d m) ≤ c.measure H := by
  cases c with
  | area => exact measure_mono sub
  | perimeter =>
    have h : IsCompact (body d m) := by
      rw [body_vertices, ← points_range]
      exact Finite.isCompact_convexHull (𝕜 := ℝ) (finite_range _)
    let i : Index d := ⟨⟨0, d.hn⟩, 0⟩
    have hn : (body d m).Nonempty := by
      rw [body_vertices, ← points_range]
      exact ⟨_, subset_convexHull ℝ _ (mem_range_self i)⟩
    exact perimeter_mono h (convex_convexHull _ _) hn hc sub

/-- A candidate outer polygon has one slot per input vertex. Its generators may
repeat, be interior or appear out of cyclic order. -/
def Covers {ι : Type} [Fintype ι] (v p : ι → Plane) : Prop :=
  ∃ w : ι → ι → ℝ, ∀ i, (∀ j, 0 ≤ w i j) ∧ ∑ j, w i j = 1 ∧
    ∑ j, w i j • v j = p i

lemma covers_self {ι : Type} [Fintype ι] (p : ι → Plane) : Covers p p := by
  classical
  refine ⟨fun i j => if j = i then 1 else 0, fun i => ?_⟩
  simp
  intro j; split <;> norm_num

theorem outer_witness {f : Family} (r : Motion) (c : Cost) (x : Input f) :
    Yes r c x ↔ 0 ≤ x.budget ∧ ∃ m : Moves x.data, (∀ i, r.allows (m i)) ∧
      Separated (normalizeConn x.data) (rigidMotionsToPlacement (scaled x.data m)) ∧
      ∃ v : Index x.data → Plane, Covers v (points x.data m) ∧
        c.measure (convexHull ℝ (range v)) ≤ ENNReal.ofReal x.budget := by
  rw [witness]
  refine and_congr_right fun _ => exists_congr fun m =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← points_range]
  constructor
  · exact fun h => ⟨_, covers_self _, h⟩
  · rintro ⟨v, ⟨w, hw⟩, hb⟩
    rw [points_range, ← body_vertices]
    refine (body_mono c _ _ (Finite.isCompact_convexHull (𝕜 := ℝ) (finite_range v)) ?_).trans hb
    rw [body_vertices, ← points_range]
    apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨i, rfl⟩
    exact mem_convexHull_of_exists_fintype (w i) v (hw i).1 (hw i).2.1
      (fun j => mem_range_self j) (hw i).2.2

end Hull
#print axioms Hull.outer_witness
