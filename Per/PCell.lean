import Cham.CellSides

/-!
# Cells of the perimeter grid

The cells of the perimeter reduction are the cells of the area reduction (`Cham.CellG`: a box
`[xL, xR] × [yB, yT]` with optional corner cuts or a roof) with one more kind of top: a **slanted
top**. In a cut block of the perimeter grid two top-row cells lose their whole top edge to a
triangle; one keeps the vertices `(xR, yT)` and `(xL, y)` (top edge going down to the left,
class `6`), the other keeps `(xR, y)` and `(xL, yT)` (top edge going up to the left, class `4`),
with `y < yT` in both cases.

`PCellG` adds the field `slant` to the fields of `CellG`. Its vertex list runs counterclockwise
from the lower left as for `CellG`; the slanted top replaces the upper part (a roof takes
precedence over a slant, a slant over the corner cuts `ne`, `nw`). As for `CellG`, the edge classes
form a chain of `Cham.Shape`, so a good cell is a strictly convex polygon (`PCellG.poly`), its
region is cut out by the normalized rows (`PCellG.region`) and is the convex hull of the vertices
(`PCellG.hull`). Without a slant everything is that of `CellG` (`verts_of_none`, `ofCellG`).

The last part collects the vertices on the four sides and the points of the sides in the cell
(`pt_right`, `pt_left`, `pt_bot`, `pt_top`, `pt_slant_true`, `pt_slant_false`), as
`Cham.CellSides` does for `CellG`.
-/

namespace Hull.Per

open Hull.Cham Set

/-- A box with optional corner cuts, a roof or a slanted top. -/
structure PCellG where
  xL : ℚ
  xR : ℚ
  yB : ℚ
  yT : ℚ
  /-- the cut at the lower left: `x` on the bottom, `y` on the left side -/
  sw : Option (ℚ × ℚ)
  /-- the cut at the lower right: `x` on the bottom, `y` on the right side -/
  se : Option (ℚ × ℚ)
  /-- the cut at the upper right: `y` on the right side, `x` on the top -/
  ne : Option (ℚ × ℚ)
  /-- the cut at the upper left: `x` on the top, `y` on the left side -/
  nw : Option (ℚ × ℚ)
  /-- the tip of a roof -/
  roof : Option (ℚ × ℚ)
  /-- a slanted top: `some (true, y)` runs from `(xR, yT)` down to `(xL, y)`, `some (false, y)`
  from `(xR, y)` up to `(xL, yT)` -/
  slant : Option (Bool × ℚ)

namespace PCellG

variable (g : PCellG)

/-- The vertices with the classes of their outgoing edges. -/
def verts : List ((ℚ × ℚ) × ℕ) :=
  (match g.sw with
    | some c => [((g.xL, c.2), 0), ((c.1, g.yB), 1)]
    | none => [((g.xL, g.yB), 1)]) ++
  ((match g.se with
    | some c => [((c.1, g.yB), 2), ((g.xR, c.2), 3)]
    | none => [((g.xR, g.yB), 3)]) ++
  (match g.roof with
    | some t => [((g.xR, g.yT), 4), (t, 6), ((g.xL, g.yT), 7)]
    | none =>
      match g.slant with
      | some (true, y) => [((g.xR, g.yT), 6), ((g.xL, y), 7)]
      | some (false, y) => [((g.xR, y), 4), ((g.xL, g.yT), 7)]
      | none =>
        (match g.ne with
          | some c => [((g.xR, c.1), 4), ((c.2, g.yT), 5)]
          | none => [((g.xR, g.yT), 5)]) ++
        (match g.nw with
          | some c => [((c.1, g.yT), 6), ((g.xL, c.2), 7)]
          | none => [((g.xL, g.yT), 7)])))

/-- Ends of the four sides. The right side ends at `y` under a slant `(false, y)`, the left side
at `y` under a slant `(true, y)`. -/
def b0 : ℚ := (g.sw.map Prod.fst).getD g.xL
def b1 : ℚ := (g.se.map Prod.fst).getD g.xR
def r0 : ℚ := (g.se.map Prod.snd).getD g.yB
def r1 : ℚ :=
  match g.slant with
  | some (false, y) => y
  | _ => (g.ne.map Prod.fst).getD g.yT
def t0 : ℚ := (g.ne.map Prod.snd).getD g.xR
def t1 : ℚ := (g.nw.map Prod.fst).getD g.xL
def l0 : ℚ :=
  match g.slant with
  | some (true, y) => y
  | _ => (g.nw.map Prod.snd).getD g.yT
def l1 : ℚ := (g.sw.map Prod.snd).getD g.yB

/-- The order conditions: those of `CellG.Good` (with the adapted side ends `r1`, `l0`), and a
slanted top comes without upper cuts and roof and goes below `yT`. -/
structure Good : Prop where
  sw : ∀ c, g.sw = some c → g.xL < c.1 ∧ g.yB < c.2
  se : ∀ c, g.se = some c → c.1 < g.xR ∧ g.yB < c.2
  ne : ∀ c, g.ne = some c → c.1 < g.yT ∧ c.2 < g.xR
  nw : ∀ c, g.nw = some c → g.xL < c.1 ∧ c.2 < g.yT
  bot : g.b0 < g.b1
  right : g.r0 < g.r1
  top : g.t1 < g.t0
  left : g.l1 < g.l0
  roof : ∀ t, g.roof = some t → g.ne = none ∧ g.nw = none ∧ g.xL < t.1 ∧ t.1 < g.xR ∧ g.yT < t.2
  slant : ∀ b y, g.slant = some (b, y) → g.ne = none ∧ g.nw = none ∧ g.roof = none ∧ y < g.yT

/-! ## Cells without a slant -/

/-- The cell of the area reduction with the same fields (the slant forgotten). -/
def toCellG : CellG := ⟨g.xL, g.xR, g.yB, g.yT, g.sw, g.se, g.ne, g.nw, g.roof⟩

end PCellG

/-- A cell of the area reduction as a cell without a slant. -/
def ofCellG (c : CellG) : PCellG := ⟨c.xL, c.xR, c.yB, c.yT, c.sw, c.se, c.ne, c.nw, c.roof, none⟩

namespace PCellG

variable {g : PCellG}

theorem toCellG_ofCellG (c : CellG) : (ofCellG c).toCellG = c := rfl

theorem ofCellG_toCellG (hs : g.slant = none) : ofCellG g.toCellG = g := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs
  subst hs
  rfl

/-- **Without a slant the vertices are those of the cell of the area reduction.** -/
theorem verts_of_none (hs : g.slant = none) : g.verts = g.toCellG.verts := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs
  subst hs
  rcases roof with _ | t <;> rfl

theorem good_of_none (h : g.Good) (hs : g.slant = none) : g.toCellG.Good := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs
  subst hs
  exact ⟨h.sw, h.se, h.ne, h.nw, h.bot, h.right, h.top, h.left, h.roof⟩

/-- **A cell of the area reduction** is a cell of the perimeter grid with the same vertices. -/
theorem ofCellG_verts (c : CellG) : (ofCellG c).verts = c.verts := verts_of_none rfl

theorem ofCellG_good_iff (c : CellG) : (ofCellG c).Good ↔ c.Good :=
  ⟨fun h => good_of_none h rfl, fun h =>
    ⟨h.sw, h.se, h.ne, h.nw, h.bot, h.right, h.top, h.left, h.roof, fun _ _ e => by cases e⟩⟩

/-- A roof excludes a slant. -/
theorem Good.slant_of_roof (hg : g.Good) {t : ℚ × ℚ} (hr : g.roof = some t) : g.slant = none := by
  rcases hs : g.slant with _ | ⟨b, y⟩
  · rfl
  · obtain ⟨-, -, hr', -⟩ := hg.slant b y hs
    rw [hr] at hr'
    cases hr'

/-! ## The chain of edge classes -/

set_option maxHeartbeats 1000000 in
/-- The vertex list of a good cell with a slanted top is chained. -/
theorem chain_slant (h : g.Good) {b : Bool} {y : ℚ} (hs : g.slant = some (b, y)) :
    EdgesOK qp (qp (g.verts.headD ((0, 0), 0)).1) g.verts ∧
      SlotsOK (g.verts.headD ((0, 0), 0)).2 g.verts := by
  obtain ⟨hne, hnw, hroof, hy⟩ := h.slant b y hs
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  obtain ⟨hsw, hse, -, -, hb, hr, -, hl, -, -⟩ := h
  simp only at hs hne hnw hroof hy hsw hse
  subst hs hne hnw hroof
  simp only [b0, b1, r0, r1, l0, l1] at hb hr hl
  rcases b <;> rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
    simp only [Option.map, Option.getD, Option.some.injEq, forall_eq', reduceCtorEq,
      IsEmpty.forall_iff, implies_true] at hb hr hl hsw hse <;>
    simp only [verts, List.cons_append, List.nil_append, List.headD_cons, EdgesOK, SlotsOK, Slot,
      qp_sub0, qp_sub1] <;>
    norm_num <;>
    (try obtain ⟨_, _⟩ := hsw) <;> (try obtain ⟨_, _⟩ := hse) <;>
    (try split_ands) <;> exact_mod_cast (by linarith)

/-- **The vertex list of a good cell is chained.** -/
theorem chain (h : g.Good) :
    EdgesOK qp (qp (g.verts.headD ((0, 0), 0)).1) g.verts ∧
      SlotsOK (g.verts.headD ((0, 0), 0)).2 g.verts := by
  rcases hs : g.slant with _ | ⟨b, y⟩
  · rw [verts_of_none hs]
    exact CellG.chain (good_of_none h hs)
  · exact chain_slant h hs

/-! ## Rows up to positive factors -/

variable (g)

/-- The rows of the four sides (normalized), the cuts, the roof and the slanted top, in the order
of the edges. -/
noncomputable def natRows : RRep :=
  (g.sw.map fun c => segRow (qp (g.xL, c.2)) (qp (c.1, g.yB))).toList ++
  ((![0, -1], -(g.yB : ℝ)) ::
  ((g.se.map fun c => segRow (qp (c.1, g.yB)) (qp (g.xR, c.2))).toList ++
  ((![1, 0], (g.xR : ℝ)) ::
  ((match g.roof with
    | some t => [segRow (qp (g.xR, g.yT)) (qp t), segRow (qp t) (qp (g.xL, g.yT))]
    | none =>
      match g.slant with
      | some (true, y) => [segRow (qp (g.xR, g.yT)) (qp (g.xL, y))]
      | some (false, y) => [segRow (qp (g.xR, y)) (qp (g.xL, g.yT))]
      | none =>
        (g.ne.map fun c => segRow (qp (g.xR, c.1)) (qp (c.2, g.yT))).toList ++
        ((![0, 1], (g.yT : ℝ)) ::
        (g.nw.map fun c => segRow (qp (c.1, g.yT)) (qp (g.xL, c.2))).toList)) ++
  [(![-1, 0], -(g.xL : ℝ))]))))

/-- The rows of the edges. -/
noncomputable def rows : RRep := ListRows qp (qp (g.verts.headD ((0, 0), 0)).1) g.verts

variable {g}

theorem natRows_of_none (hs : g.slant = none) : g.natRows = g.toCellG.natRows := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs
  subst hs
  rcases roof with _ | t <;> rfl

theorem rows_of_none (hs : g.slant = none) : g.rows = g.toCellG.rows := by
  rw [rows, CellG.rows, verts_of_none hs]

set_option maxHeartbeats 1000000 in
theorem rows_sim_slant (h : g.Good) {b : Bool} {y : ℚ} (hs : g.slant = some (b, y)) :
    List.Forall₂ Sim g.rows g.natRows := by
  obtain ⟨hne, hnw, hroof, -⟩ := h.slant b y hs
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  obtain ⟨-, -, -, -, hb, hr, -, hl, -, -⟩ := h
  simp only at hs hne hnw hroof
  subst hs hne hnw hroof
  simp only [b0, b1, r0, r1, l0, l1] at hb hr hl
  rcases b <;> rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
    simp only [Option.map, Option.getD] at hb hr hl <;>
    simp only [rows, natRows, verts, List.cons_append, List.nil_append, List.headD_cons,
      ListRows, Option.map, Option.toList, List.forall₂_cons, List.forall₂_nil_left_iff] <;>
    (try split_ands) <;>
    first
      | trivial
      | with_reducible exact Sim.refl _
      | with_reducible exact sim_bot _ _ _ hb
      | with_reducible exact sim_right _ _ _ hr
      | with_reducible exact sim_left _ _ _ hl

theorem rows_sim (h : g.Good) : List.Forall₂ Sim g.rows g.natRows := by
  rcases hs : g.slant with _ | ⟨b, y⟩
  · rw [rows_of_none hs, natRows_of_none hs]
    exact CellG.rows_sim (good_of_none h hs)
  · exact rows_sim_slant h hs

/-! ## The polygon -/

theorem length_verts (g : PCellG) : 4 ≤ g.verts.length := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  rcases roof with _ | t
  · rcases slant with _ | ⟨_ | _, y⟩
    · exact CellG.length_verts ⟨xL, xR, yB, yT, sw, se, ne, nw, none⟩
    · rcases sw with _ | _ <;> rcases se with _ | _ <;> simp [verts]
    · rcases sw with _ | _ <;> rcases se with _ | _ <;> simp [verts]
  · rcases sw with _ | _ <;> rcases se with _ | _ <;> simp [verts]

/-- The vertex count minus three. -/
def m (g : PCellG) : ℕ := g.verts.length - 3

theorem length_eq (g : PCellG) : g.verts.length = g.m + 3 := by
  have := length_verts g; unfold m; omega

theorem slotted (h : g.Good) :
    Slotted (lv qp ((0 : ℚ), (0 : ℚ)) g.verts g.m) (ls ((0 : ℚ), (0 : ℚ)) g.verts g.m) :=
  slotted_of_list _ g.verts (length_eq g) (chain h).1 (chain h).2

/-- The rational polygon of a good cell. -/
noncomputable def poly (h : g.Good) : ConnLean.RatSimplePolygon :=
  ratPoly (fun i : ZMod (g.m + 3) => (g.verts.getD i.val (((0 : ℚ), (0 : ℚ)), 0)).1) (slotted h)

theorem hSet_rows (h : g.Good) : HSet g.rows = HSet g.natRows := hSet_eq_of_forall₂ (rows_sim h)

/-- **The region of a good cell** is cut out by its normalized rows. -/
theorem region (h : g.Good) : (poly h).region = planeSet (HSet g.natRows) := by
  rw [poly, ratPoly_region, ← hSet_rows h, rows]
  congr 1
  exact hSet_lv (f := qp) ((0 : ℚ), (0 : ℚ)) g.verts (length_eq g)

/-- **The rows cut out the convex hull of the vertices.** -/
theorem hull (h : g.Good) :
    HSet g.natRows = convexHull ℝ {x | ∃ a ∈ g.verts, x = qp a.1} := by
  rw [← hSet_rows h, rows]
  exact hull_lv _ g.verts (length_eq g) (chain h).1 (chain h).2

theorem convex_region (h : g.Good) : Convex ℝ (poly h).region := by
  rw [region h]
  exact (convex_hSet _).linear_preimage toP.toLinearMap

/-- A good cell as a vertex list. -/
def toVL (h : g.Good) : VL :=
  ⟨g.verts, by have := length_verts g; omega, chain h⟩

@[simp] theorem toVL_L (h : g.Good) : (toVL h).L = g.verts := rfl

theorem hSet_toVL (h : g.Good) : HSet g.natRows = (toVL h).set := hull h

theorem toVL_ofCellG {c : CellG} (h : c.Good) :
    toVL ((ofCellG_good_iff c).2 h) = c.vl h := rfl

/-! ## The vertices on the sides -/

variable (g)

theorem r0_mem : ((g.xR, g.r0), 3) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [verts, r0]

/-- The lower end of the left side (named as `CellG.l0_mem`). -/
theorem l0_mem : ((g.xL, g.l1), (if g.sw.isSome then 0 else 1)) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩
  rcases sw with _ | c <;> simp [verts, l1]

theorem b0_mem : ((g.b0, g.yB), 1) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩
  rcases sw with _ | c <;> simp [verts, b0]

theorem b1_mem : ((g.b1, g.yB), (if g.se.isSome then 2 else 3)) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [verts, b1]

variable {g}

theorem r1_of_true {y : ℚ} (hs : g.slant = some (true, y)) (hg : g.Good) : g.r1 = g.yT := by
  obtain ⟨hne, -⟩ := hg.slant true y hs
  rw [r1, hs, hne]; rfl

theorem r1_of_false {y : ℚ} (hs : g.slant = some (false, y)) : g.r1 = y := by
  rw [r1, hs]

theorem l0_of_true {y : ℚ} (hs : g.slant = some (true, y)) : g.l0 = y := by
  rw [l0, hs]

theorem l0_of_false {y : ℚ} (hs : g.slant = some (false, y)) (hg : g.Good) : g.l0 = g.yT := by
  obtain ⟨-, hnw, -⟩ := hg.slant false y hs
  rw [l0, hs, hnw]; rfl

/-- The vertices of a slanted top going down to the left. -/
theorem slant_true_mem {y : ℚ} (hg : g.Good) (hs : g.slant = some (true, y)) :
    ((g.xR, g.yT), 6) ∈ g.verts ∧ ((g.xL, y), 7) ∈ g.verts := by
  obtain ⟨-, -, hr, -⟩ := hg.slant true y hs
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs hr
  subst hs hr
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [verts]

/-- The vertices of a slanted top going up to the left. -/
theorem slant_false_mem {y : ℚ} (hg : g.Good) (hs : g.slant = some (false, y)) :
    ((g.xR, y), 4) ∈ g.verts ∧ ((g.xL, g.yT), 7) ∈ g.verts := by
  obtain ⟨-, -, hr, -⟩ := hg.slant false y hs
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof, slant⟩ := g
  simp only at hs hr
  subst hs hr
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [verts]

/-- The upper end of the right side. -/
theorem r1_mem (hg : g.Good) : ∃ k, ((g.xR, g.r1), k) ∈ g.verts := by
  rcases hs : g.slant with _ | ⟨_ | _, y⟩
  · obtain ⟨k, hk⟩ := CellG.r1_mem (good_of_none hg hs)
    refine ⟨k, ?_⟩
    rw [verts_of_none hs]
    have e : g.r1 = g.toCellG.r1 := by rw [r1, hs]; rfl
    rw [e]
    exact hk
  · exact ⟨4, by rw [r1_of_false hs]; exact (slant_false_mem hg hs).1⟩
  · exact ⟨6, by rw [r1_of_true hs hg]; exact (slant_true_mem hg hs).1⟩

/-- The upper end of the left side. -/
theorem l0_top_mem (hg : g.Good) : ((g.xL, g.l0), 7) ∈ g.verts := by
  rcases hs : g.slant with _ | ⟨_ | _, y⟩
  · rw [verts_of_none hs]
    have e : g.l0 = g.toCellG.l0 := by rw [l0, hs]; rfl
    rw [e]
    exact CellG.l0_top_mem (good_of_none hg hs)
  · rw [l0_of_false hs hg]; exact (slant_false_mem hg hs).2
  · rw [l0_of_true hs]; exact (slant_true_mem hg hs).2

theorem t0_mem (hr : g.roof = none) (hs : g.slant = none) : ((g.t0, g.yT), 5) ∈ g.verts := by
  rw [verts_of_none hs]
  exact CellG.t0_mem (g := g.toCellG) hr

theorem t1_mem (hr : g.roof = none) (hs : g.slant = none) :
    ∃ k, ((g.t1, g.yT), k) ∈ g.verts := by
  rw [verts_of_none hs]
  exact CellG.t1_mem (g := g.toCellG) hr

/-! ## The sides -/

theorem pt_right (hg : g.Good) {y : ℚ} (h0 : g.r0 ≤ y) (h1 : y ≤ g.r1) :
    qp (g.xR, y) ∈ (toVL hg).set := by
  obtain ⟨k, hk⟩ := r1_mem hg
  exact (toVL hg).mem_vert (a := ((g.xR, g.r0), 3)) (b := ((g.xR, g.r1), k)) g.r0_mem hk rfl h0 h1

theorem pt_left (hg : g.Good) {y : ℚ} (h0 : g.l1 ≤ y) (h1 : y ≤ g.l0) :
    qp (g.xL, y) ∈ (toVL hg).set :=
  (toVL hg).mem_vert (a := ((g.xL, g.l1), _)) (b := ((g.xL, g.l0), 7)) g.l0_mem (l0_top_mem hg)
    rfl h0 h1

theorem pt_bot (hg : g.Good) {x : ℚ} (h0 : g.b0 ≤ x) (h1 : x ≤ g.b1) :
    qp (x, g.yB) ∈ (toVL hg).set :=
  (toVL hg).mem_horiz (a := ((g.b0, g.yB), 1)) (b := ((g.b1, g.yB), _)) g.b0_mem g.b1_mem rfl h0 h1

theorem pt_top (hg : g.Good) (hr : g.roof = none) (hs : g.slant = none) {x : ℚ} (h0 : g.t1 ≤ x)
    (h1 : x ≤ g.t0) : qp (x, g.yT) ∈ (toVL hg).set := by
  obtain ⟨k, hk⟩ := t1_mem hr hs
  exact (toVL hg).mem_horiz (a := ((g.t1, g.yT), k)) (b := ((g.t0, g.yT), 5)) hk (t0_mem hr hs) rfl
    h0 h1

/-- The chord from the upper end of the right side to the upper end of the left side is in the
cell; under a slant it is the slanted top. -/
theorem pt_chord (hg : g.Good) {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    qp ((1 - θ) * g.xR + θ * g.xL, (1 - θ) * g.r1 + θ * g.l0) ∈ (toVL hg).set := by
  obtain ⟨k, hk⟩ := r1_mem hg
  exact (toVL hg).mem_lerp (a := ((g.xR, g.r1), k)) (b := ((g.xL, g.l0), 7)) hk (l0_top_mem hg)
    h0 h1

/-- The points of a slanted top going down to the left. -/
theorem pt_slant_true {y : ℚ} (hg : g.Good) (hs : g.slant = some (true, y)) {θ : ℚ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : qp ((1 - θ) * g.xR + θ * g.xL, (1 - θ) * g.yT + θ * y) ∈ (toVL hg).set :=
  (toVL hg).mem_lerp (a := ((g.xR, g.yT), 6)) (b := ((g.xL, y), 7)) (slant_true_mem hg hs).1
    (slant_true_mem hg hs).2 h0 h1

/-- The points of a slanted top going up to the left. -/
theorem pt_slant_false {y : ℚ} (hg : g.Good) (hs : g.slant = some (false, y)) {θ : ℚ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) : qp ((1 - θ) * g.xR + θ * g.xL, (1 - θ) * y + θ * g.yT) ∈ (toVL hg).set :=
  (toVL hg).mem_lerp (a := ((g.xR, y), 4)) (b := ((g.xL, g.yT), 7)) (slant_false_mem hg hs).1
    (slant_false_mem hg hs).2 h0 h1

end PCellG

end Hull.Per
