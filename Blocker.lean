import HexPockets

open ConnLean Schoenflies Set MeasureTheory Hull.Cuts
noncomputable section
namespace Hull.Hex

def block := scale 10 T

lemma block_iff (x : Plane) : x ∈ block ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 4*x 0+3*x 1 ≤ 120 := by
  constructor
  · rintro ⟨y,⟨h,k,l⟩,rfl⟩
    simp only [PiLp.smul_apply,smul_eq_mul]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h,k,l⟩
    refine ⟨(10:ℝ)⁻¹ • x,?_,smul_inv_smul₀ (by norm_num) _⟩
    simp only [T,mem_setOf_eq,PiLp.smul_apply,smul_eq_mul]
    exact ⟨by linarith,by linarith,by linarith⟩

lemma block_convex : Convex ℝ block :=
  T_convex.linear_image ((10:ℝ) • (LinearMap.id : Plane →ₗ[ℝ] Plane))

def triVerts (i : ZMod 3) : ℚ × ℚ := if i = 0 then (0,0) else if i = 1 then (30,0) else (0,40)

lemma three (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

local macro "tri_edge " f:term " , " r:term : tactic =>
  `(tactic| (refine ⟨$f,$r,?_,?_,?_,?_⟩
             · intro x hx; rw [block_iff] at hx; rw [slope_apply]; linarith
             · simp (config := {decide := true}) [triVerts] <;> norm_num
             · simp (config := {decide := true}) [triVerts] <;> norm_num
             · intro j
               rcases three j with h|h|h <;> subst j <;>
                 simp (config := {decide := true}) [triVerts] <;> norm_num))

lemma block_border : Border (m := 0) (ratPointToPlane ∘ triVerts) block := by
  refine ⟨by decide,block_convex,?_,?_⟩
  · intro i
    rcases three i with rfl|rfl|rfl <;>
      simp (config := {decide := true}) [block_iff,triVerts] <;> norm_num
  intro i
  rcases three i with rfl|rfl|rfl
  · tri_edge (slope 0 (-1)), 0
  · tri_edge (slope 4 3), 120
  · tri_edge (slope (-1) 0), 0

def east : PlaneRigidMotion := ⟨Plane.mk (4/5) (-3/5),by norm_num,Plane.mk 13 25⟩
def west : PlaneRigidMotion := ⟨Plane.mk (-4/5) (3/5),by norm_num,Plane.mk (-13) 25⟩

lemma moved_iff (f : PlaneRigidMotion) (S : Set Plane) (x : Plane) :
    x ∈ f.apply '' S ↔ f.inv.apply x ∈ S := by
  constructor
  · rintro ⟨y,hy,rfl⟩; rwa [f.left_inv]
  exact fun h => ⟨_,h,f.right_inv x⟩

lemma right_eq : right = east.apply '' block := by
  ext x
  rw [moved_iff,block_iff]
  simp [right,east,PlaneRigidMotion.inv,PlaneRigidMotion.apply]
  constructor <;> intro h <;> repeat' first | constructor | linarith

lemma left_eq : left = west.apply '' block := by
  ext x
  rw [moved_iff,block_iff]
  simp [left,west,PlaneRigidMotion.inv,PlaneRigidMotion.apply]
  constructor <;> intro h <;> repeat' first | constructor | linarith

lemma block_compact : IsCompact block := by
  rw [← region block_border]
  exact SimplePolygon.isCompact_polyRegion _

lemma block_nonempty : (interior block).Nonempty := by
  rw [← region block_border,SimplePolygon.interior_polyRegion_eq]
  exact SimplePolygon.nonempty_polyInt _

lemma move_convex {K : Set Plane} (hc : Convex ℝ K) (f : PlaneRigidMotion) :
    Convex ℝ (f.apply '' K) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← f.image_segment]
  exact image_mono (hc.segment_subset hx hy)

lemma interior_move (f : PlaneRigidMotion) (K : Set Plane) :
    interior (f.apply '' K) = f.apply '' interior K :=
  (f.toHomeomorph.image_interior _).symm

lemma block_fills {f g : PlaneRigidMotion} (h : f.apply '' block ⊆ g.apply '' block) :
    f.apply '' block = g.apply '' block := by
  apply area_rigid (block_compact.image f.isometry.continuous) (move_convex block_convex g)
  · rw [interior_move]; exact block_nonempty.image _
  · exact h
  · apply le_trans (full_area (move_convex block_convex g))
    apply le_trans _ (measure_mono (interior_subset (s := f.apply '' block)))
    rw [interior_move,interior_move,motion_volume _ _ isOpen_interior,motion_volume _ _ isOpen_interior]

end Hull.Hex
#print axioms Hull.Hex.block_fills
