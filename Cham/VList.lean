import Cham.CellT

/-!
# Convex vertex lists

A list of rational vertices, each tagged with the class of its outgoing edge, whose classes
increase by one to three around the polygon, is a convex rational polygon (`VL.poly`). Its region
is the convex hull of the vertices (`VL.region`), cut out by the rows of its edges (`VL.hSet`).
Every piece of the zero tiling and of the output is given this way.
-/

namespace Hull.Cham

open Matrix Set

/-- A convex vertex list. -/
structure VL where
  L : List ((ℚ × ℚ) × ℕ)
  len : 3 ≤ L.length
  ok : EdgesOK qp (qp (L.headD ((0, 0), 0)).1) L ∧ SlotsOK (L.headD ((0, 0), 0)).2 L

namespace VL

variable (V : VL)

def m : ℕ := V.L.length - 3

theorem length_eq : V.L.length = V.m + 3 := by have := V.len; unfold m; omega

theorem slotted : Slotted (lv qp ((0 : ℚ), (0 : ℚ)) V.L V.m) (ls ((0 : ℚ), (0 : ℚ)) V.L V.m) :=
  slotted_of_list _ V.L V.length_eq V.ok.1 V.ok.2

/-- The rational polygon. -/
noncomputable def poly : ConnLean.RatSimplePolygon :=
  ratPoly (fun i : ZMod (V.m + 3) => (V.L.getD i.val (((0 : ℚ), (0 : ℚ)), 0)).1) V.slotted

/-- The rows of the edges. -/
noncomputable def rows : RRep := ListRows qp (qp (V.L.headD ((0, 0), 0)).1) V.L

/-- The vertices. -/
def pts : Set P := {x | ∃ a ∈ V.L, x = qp a.1}

/-- The convex hull of the vertices. -/
def set : Set P := convexHull ℝ V.pts

theorem hSet : HSet V.rows = V.set := hull_lv _ V.L V.length_eq V.ok.1 V.ok.2

theorem region : V.poly.region = planeSet V.set := by
  rw [poly, ratPoly_region, ← V.hSet, rows]
  congr 1
  exact hSet_lv (f := qp) ((0 : ℚ), (0 : ℚ)) V.L V.length_eq

theorem convex : Convex ℝ V.set := convex_convexHull ℝ _

theorem finite_pts : V.pts.Finite := by
  have : V.pts = (fun a : (ℚ × ℚ) × ℕ => qp a.1) '' {a | a ∈ V.L} := by
    ext x; simp only [pts, mem_setOf_eq, mem_image]; exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩,
      fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩
  rw [this]; exact (List.finite_toSet V.L).image _

theorem isCompact : IsCompact V.set := V.finite_pts.isCompact_convexHull (𝕜 := ℝ)

theorem mem_set {a : (ℚ × ℚ) × ℕ} (h : a ∈ V.L) : qp a.1 ∈ V.set :=
  subset_convexHull ℝ _ ⟨a, h, rfl⟩

/-- A convex set containing the vertices contains the whole piece. -/
theorem set_subset {K : Set P} (hK : Convex ℝ K) (h : ∀ a ∈ V.L, qp a.1 ∈ K) : V.set ⊆ K :=
  convexHull_min (fun _ ⟨a, ha, e⟩ => e ▸ h a ha) hK

end VL

/-- A good cell as a vertex list. -/
def CellG.vl (g : CellG) (h : g.Good) : VL :=
  ⟨g.verts, by have := CellG.length_verts g; omega, CellG.chain h⟩

theorem CellG.hSet_vl {g : CellG} (h : g.Good) : HSet g.natRows = (g.vl h).set := CellG.hull h

/-! ## Rows of segments -/

/-- The row of the segment `a → b` holds at `p` iff `p` is on the left of it. -/
theorem segRow_le_iff (a b p : P) :
    (segRow a b).1 ⬝ᵥ p ≤ (segRow a b).2 ↔ 0 ≤ (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) := by
  simp only [segRow, dot_two, cons_val_zero, cons_val_one]
  constructor <;> intro h <;> nlinarith

end Hull.Cham
