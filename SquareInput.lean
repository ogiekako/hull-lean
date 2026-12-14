import RationalFrames
import Upper

open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Cuts

structure ConvexInput where
  data : ConnInstance
  valid : ∀ i, Convex ℝ (data.pieces i).region

def squarePacking : Problem :=
  ⟨ConvexInput,fun x => encodeConn x.data,fun x => Fits (regions x.data) (square 1)⟩

structure Frame (S : Set Plane) (m : ℕ := 1) where
  polygon : RatSimplePolygon
  size : polygon.m = m
  region : polygon.region = S
  convex : Convex ℝ polygon.region

lemma Quadrilateral.frame {S : Set Plane} (h : Quadrilateral S) : Nonempty (Frame S) := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨⟨p,a,b,c⟩⟩

structure Frames where
  q : ℚ
  pos : 0 < q
  small : (q : ℝ) ≤ 1/4
  fixed : Fixed q
  free : Free q
  left : Frame (Ps q)
  right : Frame (Qs q)
  first : Frame (P q)
  second : Frame (Q q)

theorem frames_exist : Nonempty Frames := by
  obtain ⟨q,hq,hu,hf,hg⟩ := rational_cut
  have he : 0 < (q : ℝ) := by exact_mod_cast hq
  exact ⟨⟨q,hq,hu,hf,hg,Classical.choice (square_lower he hu).frame,
    Classical.choice (square_upper he hu).frame,Classical.choice (corner_lower he hu).frame,
    Classical.choice (corner_upper he hu).frame⟩⟩

def prepend (p : RatSimplePolygon) (d : ConnInstance) : ConnInstance :=
  ⟨d.n+1,by omega,Fin.cons p d.pieces⟩

lemma regions_prepend (p : RatSimplePolygon) (d : ConnInstance) :
    regions (prepend p d) = p.region :: regions d := by
  simp [regions,prepend,List.ofFn_succ]

lemma regions_scale (q : ℚ) (h : 0 < q) (d : ConnInstance) :
    regions (d.scale q h) = (regions d).map (scale q) := by
  simp [regions,ConnInstance.scale,RatSimplePolygon.region_scale,List.map_ofFn,Function.comp_def,scale]

def ConvexInput.add {S : Set Plane} {m : ℕ} (p : Frame S m) (x : ConvexInput) : ConvexInput :=
  ⟨prepend p.polygon x.data,fun i => by
    cases i using Fin.cases
    · exact p.convex
    · exact x.valid _⟩

def ConvexInput.shrink (q : ℚ) (h : 0 < q) (x : ConvexInput) : ConvexInput :=
  ⟨x.data.scale q h,fun i => by
    simp only [ConnInstance.scale,RatSimplePolygon.region_scale]
    exact (x.valid i).linear_image ((q:ℝ) • (LinearMap.id : Plane →ₗ[ℝ] Plane))⟩

namespace Frames
variable (k : Frames)

def triangle (x : ConvexInput) : ConvexInput :=
  ((x.shrink k.q k.pos).add k.right).add k.left

def area (x : ConvexInput) : Input .convex :=
  let out := (((k.triangle x).shrink k.q k.pos).add k.second).add k.first
  ⟨out.data,out.valid,6⟩

lemma triangle_regions (x : ConvexInput) :
    regions (k.triangle x).data = toTriangle k.q (regions x.data) := by
  simp only [triangle,ConvexInput.add,ConvexInput.shrink,regions_prepend,regions_scale,
    k.left.region,k.right.region,toTriangle]

theorem correct (x : ConvexInput) :
    Fits (regions x.data) (square 1) ↔ Yes .rigid .area (k.area x) := by
  have he : 0 < (k.q : ℝ) := by exact_mod_cast k.pos
  have hr := regular_regions x.data
  rw [area_input _ (by rfl)]
  change _ ↔ AreaSix (regions (prepend k.first.polygon
    (prepend k.second.polygon ((k.triangle x).data.scale k.q k.pos))))
  rw [regions_prepend,regions_prepend,regions_scale,k.first.region,k.second.region,
    k.triangle_regions]
  exact ((area_correct he k.small k.free (triangle_regular he k.small hr)).trans
    (triangle_correct he k.small k.fixed hr)).symm

end Frames
end Hull.Cuts
#print axioms Hull.Cuts.Frames.correct
#print axioms Hull.Cuts.frames_exist
