import SquareTM
import HexLayout
open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

theorem perimeter_input {a : Family} (x : Input a) (h : x.budget = 292) :
    Yes .rigid .perimeter x ↔ Budget (regions x.data) := by
  unfold Budget
  simp_rw [input_layout]
  unfold Yes
  rw [h]
  norm_num [Motion.allows]
  constructor
  · rintro ⟨m,pack,hb⟩
    have eq := (body_vertices x.data m).trans
      (congrArg (convexHull ℝ) (points_range x.data m).symm)
    refine ⟨_,⟨m,pack,rfl⟩,_,finite_range (points x.data m),?_⟩
    rw [← eq]
    exact ⟨subset_convexHull ℝ _,by simpa using hb⟩
  · rintro ⟨_,⟨m,pack,rfl⟩,V,hv,inc,hb⟩
    have hk : IsCompact (body x.data m) := by
      rw [body_vertices,← points_range]
      exact Finite.isCompact_convexHull (𝕜 := ℝ) (finite_range _)
    have sub : body x.data m ⊆ convexHull ℝ V :=
      convexHull_min inc (convex_convexHull _ _)
    have hn : (body x.data m).Nonempty :=
      (contains_interior x.data m (subset_convexHull ℝ _)).mono interior_subset
    norm_num at hb
    exact ⟨m,pack,(perimeter_mono hk (convex_convexHull _ _) hn
      (Finite.isCompact_convexHull (𝕜 := ℝ) hv) sub).trans hb⟩

structure Kit where
  cuts : Frames
  hexagon : Frame G 3
  triangle : Frame block 0

theorem kit_exists : Nonempty Kit := by
  obtain ⟨k⟩ := frames_exist
  obtain ⟨g,gm,ge,gc⟩ := realize hex_border
  obtain ⟨p,pm,pe,pc⟩ := realize block_border
  exact ⟨⟨k,⟨g,gm,ge,gc⟩,⟨p,pm,pe,pc⟩⟩⟩

namespace Kit
variable (k : Kit)

def output (x : ConvexInput) : Input .convex :=
  let y := (k.cuts.triangle x).shrink 10 (by norm_num)
  let z := ((y.add k.triangle).add k.hexagon).add k.hexagon
  ⟨z.data,z.valid,292⟩

theorem correct (x : ConvexInput) :
    Fits (regions x.data) (square 1) ↔ Yes .rigid .perimeter (k.output x) := by
  have hq : 0 < (k.cuts.q : ℝ) := by exact_mod_cast k.cuts.pos
  have hr := regular_regions x.data
  have ht := triangle_regular hq k.cuts.small hr
  have hs := scale_regular (by norm_num : (10:ℝ) ≠ 0) ht
  have hb := solid_of_convex block_convex block_nonempty
  rw [perimeter_input _ (by rfl)]
  simp only [output,ConvexInput.add,ConvexInput.shrink,regions_prepend,regions_scale,
    k.hexagon.region,k.triangle.region,k.cuts.triangle_regions]
  norm_num
  rw [budget_iff (hs.cons hb),cap_layout hs]
  have h := fits_scale (L := toTriangle k.cuts.q (regions x.data))
    (by norm_num : (10:ℝ) ≠ 0) 0 T
  have eq : shift (by norm_num : (10:ℝ) ≠ 0) 0 '' T = block := by
    have t : ⇑(shift (by norm_num : (10:ℝ) ≠ 0) 0) = fun x => (10:ℝ) • x := by
      funext x; exact zero_add _
    rw [t]; rfl
  rw [eq] at h
  exact (h.trans (triangle_correct hq k.cuts.small k.cuts.fixed hr)).symm

lemma output_tm : PolyTM squarePacking.code (@encode .convex) k.output := by
  have t := k.cuts.triangle_tm
  have b := (t.comp (shrink_tm 10 (by norm_num))).comp (prepend_tm k.triangle.polygon)
  have p := prepend_tm k.hexagon.polygon
  exact combine ((b.comp p).comp p) (PolyTM.const _ encRat 292) (fun _ => rfl)

end Kit

theorem perimeter_reduction : Reduces squarePacking (problem .rigid .perimeter .convex) := by
  obtain ⟨k⟩ := kit_exists
  exact ⟨⟨k.output,k.correct,Classical.choice k.output_tm⟩⟩

end Hull.Hex
namespace Hull

theorem square_to_rigid (c : Cost) (f : Family) :
    Reduces Cuts.squarePacking (problem .rigid c f) := by
  have h : Reduces Cuts.squarePacking (problem .rigid c .convex) := by
    cases c
    · exact Cuts.square_reduction
    · exact Hex.perimeter_reduction
  cases f
  · exact h
  · exact h.trans (forget _ _)

theorem rigid_of_square (h : Reduces etr Cuts.squarePacking) (c : Cost) (f : Family) :
    Complete .rigid c (problem .rigid c f) :=
  ⟨etr_upper _ _ _,fun _ ha => Reduces.trans ha (h.trans (square_to_rigid c f))⟩

end Hull
#print axioms Hull.square_to_rigid
#print axioms Hull.rigid_of_square
