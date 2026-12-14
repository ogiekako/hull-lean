import HexBody
open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

lemma region {m : ℕ} {v : ZMod (m+3) → Plane} {K : Set Plane} (b : Border v K) :
    (⟨m,b.poly⟩ : SimplePolygon).polyRegion = K := by
  apply region_of_boundary _ b.convex
  · rintro _ ⟨i,rfl⟩
    exact b.mem i
  · change Disjoint _ (⋃ i, b.poly.edge i)
    exact disjoint_iUnion_right.mpr b.avoids

lemma per_H : Cost.perimeter.measure H = ENNReal.ofReal 292 := by
  rw [← region oct_border,perimeter_eq]
  let v := ratPointToPlane ∘ oct
  change ENNReal.ofReal (∑ i : ZMod 8, dist (v i) (v (i+1))) = _
  have dist_eq (i : ZMod 8) : dist (v i) (v (i+1)) =
      if i = 0 ∨ i = 4 then 40 else if i = 1 ∨ i = 5 then 50
      else if i = 2 ∨ i = 6 then 30 else 26 := by
    symm
    rw [← lengthTest_iff]
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) [v,oct,LengthTest] <;> norm_num
  have all : (Finset.univ : Finset (ZMod 8)) = {0,1,2,3,4,5,6,7} := by decide
  simp_rw [dist_eq]
  rw [all]
  simp (config := {decide := true}) [Finset.sum_insert]
  norm_num

def upper := (fun x => x + up) '' G

lemma up_iff (x : Plane) : x ∈ upper ↔ x-up ∈ G := by
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa
  · exact fun h => ⟨_,h,sub_add_cancel _ _⟩

lemma frame_sub : G ∪ upper ⊆ H := by
  intro x hx
  rw [mem_union,up_iff] at hx
  simp [G,H,abs_le,up] at hx ⊢
  rcases hx with h|h <;> repeat' first | constructor | linarith

lemma H_hull : convexHull ℝ (G ∪ upper) = H := by
  apply subset_antisymm (convexHull_min frame_sub convex_H)
  have h := polyRegion_subset_convexHull_vertices (⟨5,oct_border.poly⟩ : SimplePolygon)
  rw [region oct_border] at h
  refine h.trans (convexHull_mono ?_)
  change range (ratPointToPlane ∘ oct) ⊆ _
  rintro _ ⟨i,rfl⟩
  rw [mem_union,up_iff]
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) [oct,up,G] <;> norm_num

end Hull.Hex
#print axioms Hull.Hex.per_H
#print axioms Hull.Hex.H_hull
