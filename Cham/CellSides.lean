import Cham.EdgeContact

/-!
# Points on the sides of a cell

Every point of a side of a cell between the ends of that side is in the cell.
-/

namespace Hull.Cham

open Set

/-- A point between two vertices (rational interpolation) is in the piece. -/
theorem VL.mem_lerp (V : VL) {a b : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) (hb : b ∈ V.L) {θ : ℚ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    qp ((1 - θ) * a.1.1 + θ * b.1.1, (1 - θ) * a.1.2 + θ * b.1.2) ∈ V.set := by
  have := V.convex (V.mem_set ha) (V.mem_set hb) (a := 1 - (θ : ℝ)) (b := θ)
    (by have : (θ : ℝ) ≤ 1 := by exact_mod_cast h1
        linarith) (by exact_mod_cast h0) (by ring)
  convert this using 1
  funext c; fin_cases c <;> simp [qp]

/-- A point of a vertical segment between two vertices. -/
theorem VL.mem_vert (V : VL) {a b : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) (hb : b ∈ V.L)
    (hx : a.1.1 = b.1.1) {y : ℚ} (h0 : a.1.2 ≤ y) (h1 : y ≤ b.1.2) : qp (a.1.1, y) ∈ V.set := by
  rcases (h0.trans h1).lt_or_eq with hlt | heq
  · have hd : 0 < b.1.2 - a.1.2 := by linarith
    have := V.mem_lerp ha hb (θ := (y - a.1.2) / (b.1.2 - a.1.2)) (div_nonneg (by linarith) hd.le)
      (by rw [div_le_one hd]; linarith)
    have e : ((1 - (y - a.1.2) / (b.1.2 - a.1.2)) * a.1.1 + (y - a.1.2) / (b.1.2 - a.1.2) * b.1.1,
        (1 - (y - a.1.2) / (b.1.2 - a.1.2)) * a.1.2 + (y - a.1.2) / (b.1.2 - a.1.2) * b.1.2) =
        (a.1.1, y) := by
      rw [← hx]
      refine Prod.ext (by ring) ?_
      simp only; field_simp; ring
    rw [← e]; exact this
  · have : y = a.1.2 := by linarith
    rw [this]; exact V.mem_set ha

/-- A point of a horizontal segment between two vertices. -/
theorem VL.mem_horiz (V : VL) {a b : (ℚ × ℚ) × ℕ} (ha : a ∈ V.L) (hb : b ∈ V.L)
    (hy : a.1.2 = b.1.2) {x : ℚ} (h0 : a.1.1 ≤ x) (h1 : x ≤ b.1.1) : qp (x, a.1.2) ∈ V.set :=
  V.mem_between ha hb hy h0 h1

namespace CellG

variable (g : CellG)

theorem r0_mem : ((g.xR, g.r0), 3) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [CellG.verts, CellG.r0]

theorem l0_mem : ((g.xL, g.l1), (if g.sw.isSome then 0 else 1)) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  rcases sw with _ | c <;> simp [CellG.verts, CellG.l1]

theorem b0_mem : ((g.b0, g.yB), 1) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  rcases sw with _ | c <;> simp [CellG.verts, CellG.b0]

theorem b1_mem : ((g.b1, g.yB), (if g.se.isSome then 2 else 3)) ∈ g.verts := by
  rcases g with ⟨xL, xR, yB, yT, sw, se, ne, nw, roof⟩
  rcases sw with _ | c <;> rcases se with _ | d <;> simp [CellG.verts, CellG.b1]

variable {g}

theorem r1_mem (hg : g.Good) : ∃ k, ((g.xR, g.r1), k) ∈ g.verts := by
  rcases hr : g.roof with _ | t
  · rcases hn : g.ne with _ | c
    · refine ⟨5, ?_⟩
      rw [CellG.verts_eq, hr, hn]; simp [CellG.r1, hn]
    · refine ⟨4, ?_⟩
      rw [CellG.verts_eq, hr, hn]; simp [CellG.r1, hn]
  · obtain ⟨hne, -⟩ := hg.roof t hr
    refine ⟨4, ?_⟩
    rw [CellG.verts_eq, hr]; simp [CellG.r1, hne]

theorem l0_top_mem (hg : g.Good) : ((g.xL, g.l0), 7) ∈ g.verts := by
  rcases hr : g.roof with _ | t
  · rcases hn : g.nw with _ | c
    · rw [CellG.verts_eq, hr, hn]; simp [CellG.l0, hn]
    · rw [CellG.verts_eq, hr, hn]; simp [CellG.l0, hn]
  · obtain ⟨-, hnw, -⟩ := hg.roof t hr
    rw [CellG.verts_eq, hr]; simp [CellG.l0, hnw]

theorem t0_mem (hr : g.roof = none) : ((g.t0, g.yT), 5) ∈ g.verts := by
  rcases hn : g.ne with _ | c
  · rw [CellG.verts_eq, hr, hn]; simp [CellG.t0, hn]
  · rw [CellG.verts_eq, hr, hn]; simp [CellG.t0, hn]

theorem t1_mem (hr : g.roof = none) : ∃ k, ((g.t1, g.yT), k) ∈ g.verts := by
  rcases hn : g.nw with _ | c
  · exact ⟨7, by rw [CellG.verts_eq, hr, hn]; simp [CellG.t1, hn]⟩
  · exact ⟨6, by rw [CellG.verts_eq, hr, hn]; simp [CellG.t1, hn]⟩

/-! ## The sides -/

theorem pt_right (hg : g.Good) {y : ℚ} (h0 : g.r0 ≤ y) (h1 : y ≤ g.r1) :
    qp (g.xR, y) ∈ (g.vl hg).set := by
  obtain ⟨k, hk⟩ := r1_mem hg
  exact (g.vl hg).mem_vert (a := ((g.xR, g.r0), 3)) (b := ((g.xR, g.r1), k)) g.r0_mem hk rfl h0 h1

theorem pt_left (hg : g.Good) {y : ℚ} (h0 : g.l1 ≤ y) (h1 : y ≤ g.l0) :
    qp (g.xL, y) ∈ (g.vl hg).set :=
  (g.vl hg).mem_vert (a := ((g.xL, g.l1), _)) (b := ((g.xL, g.l0), 7)) g.l0_mem (l0_top_mem hg)
    rfl h0 h1

theorem pt_bot (hg : g.Good) {x : ℚ} (h0 : g.b0 ≤ x) (h1 : x ≤ g.b1) :
    qp (x, g.yB) ∈ (g.vl hg).set :=
  (g.vl hg).mem_horiz (a := ((g.b0, g.yB), 1)) (b := ((g.b1, g.yB), _)) g.b0_mem g.b1_mem rfl h0 h1

theorem pt_top (hg : g.Good) (hr : g.roof = none) {x : ℚ} (h0 : g.t1 ≤ x) (h1 : x ≤ g.t0) :
    qp (x, g.yT) ∈ (g.vl hg).set := by
  obtain ⟨k, hk⟩ := t1_mem hr
  exact (g.vl hg).mem_horiz (a := ((g.t1, g.yT), k)) (b := ((g.t0, g.yT), 5)) hk (t0_mem hr) rfl
    h0 h1

end CellG

end Hull.Cham
