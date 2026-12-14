import Cham.Shape

/-!
# Boxes with cut corners

Every piece of the grid is a box `[xL, xR] × [yB, yT]` with optional straight cuts at its four
corners, or with a roof: two edges from the upper corners up to a tip. The vertex list runs
counterclockwise from the lower left; its edge classes are a subsequence of `0, …, 7` containing
the four sides, so the general theorem of `Cham.Shape` makes it a strictly convex polygon.
-/

namespace Hull.Cham

open Set

/-- A box with optional corner cuts or a roof. -/
structure CellG where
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

namespace CellG

variable (g : CellG)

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
      (match g.ne with
        | some c => [((g.xR, c.1), 4), ((c.2, g.yT), 5)]
        | none => [((g.xR, g.yT), 5)]) ++
      (match g.nw with
        | some c => [((c.1, g.yT), 6), ((g.xL, c.2), 7)]
        | none => [((g.xL, g.yT), 7)])))

/-- Ends of the four sides. -/
def b0 : ℚ := (g.sw.map Prod.fst).getD g.xL
def b1 : ℚ := (g.se.map Prod.fst).getD g.xR
def r0 : ℚ := (g.se.map Prod.snd).getD g.yB
def r1 : ℚ := (g.ne.map Prod.fst).getD g.yT
def t0 : ℚ := (g.ne.map Prod.snd).getD g.xR
def t1 : ℚ := (g.nw.map Prod.fst).getD g.xL
def l0 : ℚ := (g.nw.map Prod.snd).getD g.yT
def l1 : ℚ := (g.sw.map Prod.snd).getD g.yB

/-- The order conditions. -/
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

end CellG

/-- Rational points in `P`. -/
def qp (a : ℚ × ℚ) : P := ![(a.1 : ℝ), (a.2 : ℝ)]

@[simp] theorem qp0 (a : ℚ × ℚ) : qp a 0 = a.1 := rfl
@[simp] theorem qp1 (a : ℚ × ℚ) : qp a 1 = a.2 := rfl

theorem qp_sub0 (a b : ℚ × ℚ) : (qp b - qp a) 0 = (b.1 : ℝ) - a.1 := rfl
theorem qp_sub1 (a b : ℚ × ℚ) : (qp b - qp a) 1 = (b.2 : ℝ) - a.2 := rfl

namespace CellG

variable {g : CellG}

set_option maxHeartbeats 1000000 in
/-- **The vertex list of a good cell is chained.** -/
theorem chain (h : g.Good) :
    EdgesOK qp (qp (g.verts.headD ((0, 0), 0)).1) g.verts ∧
      SlotsOK (g.verts.headD ((0, 0), 0)).2 g.verts := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩ := g
  obtain ⟨hsw, hse, hne, hnw, hb, hr, ht, hl, hroof⟩ := h
  simp only [b0, b1, r0, r1, t0, t1, l0, l1] at hb hr ht hl
  simp only at hsw hse hne hnw hroof
  rcases roof with _ | ⟨tx, ty⟩
  · rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
      rcases ne with _ | ⟨ny, nx⟩ <;> rcases nw with _ | ⟨wx, wy⟩ <;>
      simp only [Option.map, Option.getD, Option.some.injEq, forall_eq', reduceCtorEq,
        IsEmpty.forall_iff, implies_true] at hb hr ht hl hsw hse hne hnw <;>
      simp only [verts, List.cons_append, List.nil_append, List.headD_cons, EdgesOK, SlotsOK, Slot,
        qp_sub0, qp_sub1] <;>
      norm_num <;>
      (try obtain ⟨_, _⟩ := hsw) <;> (try obtain ⟨_, _⟩ := hse) <;>
      (try obtain ⟨_, _⟩ := hne) <;> (try obtain ⟨_, _⟩ := hnw) <;>
      refine ⟨?_, ?_⟩ <;> (try split_ands) <;> exact_mod_cast (by linarith)
  · obtain ⟨hne0, hnw0, h1, h2, h3⟩ := hroof _ rfl
    subst hne0; subst hnw0
    rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
      simp only [Option.map, Option.getD, Option.some.injEq, forall_eq', reduceCtorEq,
        IsEmpty.forall_iff, implies_true] at hb hr ht hl hsw hse <;>
      simp only [verts, List.cons_append, List.nil_append, List.headD_cons, EdgesOK, SlotsOK, Slot,
        qp_sub0, qp_sub1] <;>
      norm_num <;>
      (try obtain ⟨_, _⟩ := hsw) <;> (try obtain ⟨_, _⟩ := hse) <;>
      refine ⟨?_, ?_⟩ <;> (try split_ands) <;> exact_mod_cast (by linarith)

end CellG

/-! ## Rows up to positive factors -/

/-- Two rows are positive multiples of each other. -/
def Sim (q q' : P × ℝ) : Prop := ∃ μ : ℝ, 0 < μ ∧ q.1 = μ • q'.1 ∧ q.2 = μ * q'.2

theorem Sim.refl (q : P × ℝ) : Sim q q := ⟨1, one_pos, by simp, by simp⟩

theorem Sim.iff {q q' : P × ℝ} (h : Sim q q') (y : P) : q.1 ⬝ᵥ y ≤ q.2 ↔ q'.1 ⬝ᵥ y ≤ q'.2 := by
  obtain ⟨μ, hμ, h1, h2⟩ := h
  rw [h1, h2, smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_iff_of_pos_left hμ

theorem hSet_eq_of_forall₂ : ∀ {A B : RRep}, List.Forall₂ Sim A B → HSet A = HSet B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    rw [List.forall₂_cons] at h
    have ih := hSet_eq_of_forall₂ h.2
    ext y
    have e : ∀ (q : P × ℝ) (L : RRep), y ∈ HSet (q :: L) ↔ q.1 ⬝ᵥ y ≤ q.2 ∧ y ∈ HSet L := by
      intro q L
      simp only [HSet, List.mem_cons, mem_setOf_eq, forall_eq_or_imp]
    rw [e, e, h.1.iff, ih]

theorem sim_bot (a b y : ℚ) (h : a < b) :
    Sim (segRow (qp (a, y)) (qp (b, y))) (![0, -1], -(y : ℝ)) := by
  refine ⟨(b : ℝ) - a, by exact_mod_cast sub_pos.2 h, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [segRow, qp]
  · simp [segRow, qp]; ring

theorem sim_right (x a b : ℚ) (h : a < b) :
    Sim (segRow (qp (x, a)) (qp (x, b))) (![1, 0], (x : ℝ)) := by
  refine ⟨(b : ℝ) - a, by exact_mod_cast sub_pos.2 h, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [segRow, qp]
  · simp [segRow, qp]

theorem sim_top (a b y : ℚ) (h : b < a) :
    Sim (segRow (qp (a, y)) (qp (b, y))) (![0, 1], (y : ℝ)) := by
  refine ⟨(a : ℝ) - b, by exact_mod_cast sub_pos.2 h, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [segRow, qp]
  · simp [segRow, qp]

theorem sim_left (x a b : ℚ) (h : b < a) :
    Sim (segRow (qp (x, a)) (qp (x, b))) (![-1, 0], -(x : ℝ)) := by
  refine ⟨(a : ℝ) - b, by exact_mod_cast sub_pos.2 h, ?_, ?_⟩
  · ext c; fin_cases c <;> simp [segRow, qp]
  · simp [segRow, qp]; ring

namespace CellG

variable (g : CellG)

/-- The rows of the four sides (normalized), the cuts and the roof, in the order of the edges. -/
noncomputable def natRows : RRep :=
  (g.sw.map fun c => segRow (qp (g.xL, c.2)) (qp (c.1, g.yB))).toList ++
  ((![0, -1], -(g.yB : ℝ)) ::
  ((g.se.map fun c => segRow (qp (c.1, g.yB)) (qp (g.xR, c.2))).toList ++
  ((![1, 0], (g.xR : ℝ)) ::
  ((match g.roof with
    | some t => [segRow (qp (g.xR, g.yT)) (qp t), segRow (qp t) (qp (g.xL, g.yT))]
    | none =>
      (g.ne.map fun c => segRow (qp (g.xR, c.1)) (qp (c.2, g.yT))).toList ++
      ((![0, 1], (g.yT : ℝ)) ::
      (g.nw.map fun c => segRow (qp (c.1, g.yT)) (qp (g.xL, c.2))).toList)) ++
  [(![-1, 0], -(g.xL : ℝ))]))))

/-- The rows of the edges. -/
noncomputable def rows : RRep := ListRows qp (qp (g.verts.headD ((0, 0), 0)).1) g.verts

variable {g}

set_option maxHeartbeats 1000000 in
theorem rows_sim (h : g.Good) : List.Forall₂ Sim g.rows g.natRows := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩ := g
  obtain ⟨hsw, hse, hne, hnw, hb, hr, ht, hl, hroof⟩ := h
  simp only [b0, b1, r0, r1, t0, t1, l0, l1] at hb hr ht hl
  simp only at hsw hse hne hnw hroof
  rcases roof with _ | ⟨tx, ty⟩
  · rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
      rcases ne with _ | ⟨ny, nx⟩ <;> rcases nw with _ | ⟨wx, wy⟩ <;>
      simp only [Option.map, Option.getD] at hb hr ht hl <;>
      simp only [rows, natRows, verts, List.cons_append, List.nil_append, List.headD_cons,
        ListRows, Option.map, Option.toList, List.forall₂_cons, List.forall₂_nil_left_iff] <;>
      refine ⟨?_, ?_⟩ <;> (try split_ands) <;>
      first
        | trivial
        | with_reducible exact Sim.refl _
        | with_reducible exact sim_bot _ _ _ hb
        | with_reducible exact sim_right _ _ _ hr
        | with_reducible exact sim_top _ _ _ ht
        | with_reducible exact sim_left _ _ _ hl
  · obtain ⟨hne0, hnw0, -, -, -⟩ := hroof _ rfl
    subst hne0; subst hnw0
    rcases sw with _ | ⟨sx, sy⟩ <;> rcases se with _ | ⟨ex, ey⟩ <;>
      simp only [Option.map, Option.getD] at hb hr ht hl <;>
      simp only [rows, natRows, verts, List.cons_append, List.nil_append, List.headD_cons,
        ListRows, Option.map, Option.toList, List.forall₂_cons, List.forall₂_nil_left_iff] <;>
      refine ⟨?_, ?_⟩ <;> (try split_ands) <;>
      first
        | trivial
        | with_reducible exact Sim.refl _
        | with_reducible exact sim_bot _ _ _ hb
        | with_reducible exact sim_right _ _ _ hr
        | with_reducible exact sim_top _ _ _ ht
        | with_reducible exact sim_left _ _ _ hl

end CellG

namespace CellG

variable {g : CellG}

theorem length_verts (g : CellG) : 4 ≤ g.verts.length := by
  obtain ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩ := g
  rcases sw with _ | _ <;> rcases se with _ | _ <;> rcases roof with _ | _ <;>
    rcases ne with _ | _ <;> rcases nw with _ | _ <;> simp [verts]

/-- The vertex count minus three. -/
def m (g : CellG) : ℕ := g.verts.length - 3

theorem length_eq (g : CellG) : g.verts.length = g.m + 3 := by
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

end CellG

end Hull.Cham
