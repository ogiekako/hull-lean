import Cham.VList

/-!
# The pieces other than the grid cells

The anchors, the top pieces, the base and the two walls as convex vertex lists (`VL`), in a form
generic in their coordinates. The top piece is the triangle of the zero tiling or, with a tip,
the quadrilateral of the output.
-/

namespace Hull.Cham

open Matrix Set

namespace Pc'

/-- The left anchor with apex `(a/5, Y)` and vertical side on `x = 0`. -/
def ancL (Y a : ℚ) (h : 0 < a) : VL where
  L := [((0, Y - 1 / 5), 2), ((a / 5, Y), 4), ((0, Y + 1 / 5), 7)]
  len := by simp
  ok := by
    have : (0 : ℝ) < a := by exact_mod_cast h
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The right anchor with apex `(W - a/5, Y)` and vertical side on `x = W`. -/
def ancR (Wq Y a : ℚ) (h : 0 < a) : VL where
  L := [((Wq - a / 5, Y), 0), ((Wq, Y - 1 / 5), 3), ((Wq, Y + 1 / 5), 6)]
  len := by simp
  ok := by
    have : (0 : ℝ) < a := by exact_mod_cast h
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; linarith

/-- The top piece over the seam `X`: lower sides of slopes `∓g` from the apex `(X, H - 1/5)` to
height `H - hc`, closed by a flat top or by a tip. -/
def topList (X Hq e hc : ℚ) : Option (ℚ × ℚ) → List ((ℚ × ℚ) × ℕ)
  | none => [((X - e, Hq - hc), 0), ((X, Hq - 1 / 5), 2), ((X + e, Hq - hc), 5)]
  | some t => [((X - e, Hq - hc), 0), ((X, Hq - 1 / 5), 2), ((X + e, Hq - hc), 4), (t, 6)]

def top (X Hq e hc : ℚ) (tip : Option (ℚ × ℚ)) (he : 0 < e) (hc5 : hc < 1 / 5)
    (ht : ∀ t, tip = some t → X - e < t.1 ∧ t.1 < X + e ∧ Hq - hc < t.2) : VL where
  L := topList X Hq e hc tip
  len := by cases tip <;> simp [topList]
  ok := by
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hc' : (hc : ℝ) < 1 / 5 := by
      have := (Rat.cast_lt (K := ℝ)).2 hc5; push_cast at this; exact this
    rcases tip with _ | ⟨t1, t2⟩
    · simp only [topList, EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
      simp; split_ands <;> linarith
    · obtain ⟨h1, h2, h3⟩ := ht _ rfl
      have h1' : (X : ℝ) - e < t1 := by exact_mod_cast h1
      have h2' : (t1 : ℝ) < X + e := by exact_mod_cast h2
      have h3' : (Hq : ℝ) - hc < t2 := by exact_mod_cast h3
      simp only [topList, EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
      simp; split_ands <;> linarith

/-- The base `[-7, W+7] × [-T, 0]` with the triangle of slopes `±1/5` below. -/
def base (Wq T : ℚ) (hW : 0 < Wq) (hT : 0 < T) : VL where
  L := [((-7, -T), 0), ((Wq / 2, -T - (Wq / 2 + 7) / 5), 2), ((Wq + 7, -T), 3), ((Wq + 7, 0), 5),
    ((-7, 0), 7)]
  len := by simp
  ok := by
    have : (0 : ℝ) < Wq := by exact_mod_cast hW
    have : (0 : ℝ) < T := by exact_mod_cast hT
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The left wall with vertices `(-7,0), (0,0), (0,H), (-7,H-1)`. -/
def wl (Hq : ℚ) (hH : 1 < Hq) : VL where
  L := [((-7, 0), 1), ((0, 0), 3), ((0, Hq), 6), ((-7, Hq - 1), 7)]
  len := by simp
  ok := by
    have : (1 : ℝ) < Hq := by exact_mod_cast hH
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-- The right wall, the reflection of the left one in `x = W/2`. -/
def wr (Wq Hq : ℚ) (hH : 1 < Hq) : VL where
  L := [((Wq, 0), 1), ((Wq + 7, 0), 3), ((Wq + 7, Hq - 1), 4), ((Wq, Hq), 7)]
  len := by simp
  ok := by
    have : (1 : ℝ) < Hq := by exact_mod_cast hH
    simp only [EdgesOK, SlotsOK, List.headD_cons, Slot, qp]
    simp; split_ands <;> linarith

/-! ## The half-plane forms of the zero tiling -/

theorem hSet_ancL (Y a : ℚ) (h : 0 < a) :
    HSet [(![-1, 0], 0), (![1, -(a : ℝ)], -((a : ℝ) * ((Y : ℝ) - 1 / 5))),
      (![1, (a : ℝ)], (a : ℝ) * ((Y : ℝ) + 1 / 5))] = (ancL Y a h).set := by
  rw [← VL.hSet]
  simp only [VL.rows, ancL, ListRows, List.headD_cons]
  have s1 := sim_seg (0, Y - 1 / 5) (a / 5, Y) 1 (-(a : ℝ)) (-((a : ℝ) * ((Y : ℝ) - 1 / 5))) (1 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s2 := sim_seg (a / 5, Y) (0, Y + 1 / 5) 1 (a : ℝ) ((a : ℝ) * ((Y : ℝ) + 1 / 5)) (1 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s3 := sim_seg (0, Y + 1 / 5) (0, Y - 1 / 5) (-1) 0 0 (2 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s3.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s2.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩

theorem hSet_ancR (Wq Y a : ℚ) (h : 0 < a) :
    HSet [(![1, 0], (Wq : ℝ)), (![-1, -(a : ℝ)], -(Wq : ℝ) - (a : ℝ) * ((Y : ℝ) - 1 / 5)),
      (![-1, (a : ℝ)], -(Wq : ℝ) + (a : ℝ) * ((Y : ℝ) + 1 / 5))] = (ancR Wq Y a h).set := by
  rw [← VL.hSet]
  simp only [VL.rows, ancR, ListRows, List.headD_cons]
  have s1 := sim_seg (Wq - a / 5, Y) (Wq, Y - 1 / 5) (-1) (-(a : ℝ))
    (-(Wq : ℝ) - (a : ℝ) * ((Y : ℝ) - 1 / 5)) (1 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s2 := sim_seg (Wq, Y - 1 / 5) (Wq, Y + 1 / 5) 1 0 (Wq : ℝ) (2 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s3 := sim_seg (Wq, Y + 1 / 5) (Wq - a / 5, Y) (-1) (a : ℝ)
    (-(Wq : ℝ) + (a : ℝ) * ((Y : ℝ) + 1 / 5)) (1 / 5)
    (by norm_num) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s2.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s3.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩

theorem hSet_top (X Hq g e : ℚ) (he : e * g = 1 / 5) (h1 : 0 < e) (h2 : (0 : ℚ) < 1 / 5)
    (h3 : ∀ t, (none : Option (ℚ × ℚ)) = some t → X - e < t.1 ∧ t.1 < X + e ∧ Hq - 0 < t.2) :
    HSet [(![0, 1], (Hq : ℝ)), (![-(g : ℝ), -1], -((g : ℝ) * X + Hq - 1 / 5)),
      (![(g : ℝ), -1], (g : ℝ) * X - Hq + 1 / 5)] = (top X Hq e 0 none h1 h2 h3).set := by
  rw [← VL.hSet]
  simp only [VL.rows, top, topList, ListRows, List.headD_cons]
  have he' : (e : ℝ) * g = 1 / 5 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) he; push_cast at this; exact this
  have s1 := sim_seg (X - e, Hq - 0) (X, Hq - 1 / 5) (-(g : ℝ)) (-1)
    (-((g : ℝ) * X + Hq - 1 / 5)) e
    (by exact_mod_cast h1) (by push_cast; linear_combination he') (by push_cast; ring)
    (by push_cast; linear_combination he')
  have s2 := sim_seg (X, Hq - 1 / 5) (X + e, Hq - 0) (g : ℝ) (-1) ((g : ℝ) * X - Hq + 1 / 5) e
    (by exact_mod_cast h1) (by push_cast; linear_combination -he') (by push_cast; ring)
    (by push_cast; ring)
  have s3 := sim_seg (X + e, Hq - 0) (X - e, Hq - 0) 0 1 (Hq : ℝ) (2 * e)
    (by have : (0 : ℝ) < e := by exact_mod_cast h1
        linarith) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s3.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s2.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩

theorem hSet_base (Wq T : ℚ) (hW : 0 < Wq) (hT : 0 < T) :
    HSet (baseRep (Wq : ℝ) (T : ℝ)) = (base Wq T hW hT).set := by
  rw [← VL.hSet]
  simp only [VL.rows, base, ListRows, List.headD_cons, baseRep]
  have hW' : (0 : ℝ) < Wq := by exact_mod_cast hW
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have s1 := sim_seg (-7, -T) (Wq / 2, -T - (Wq / 2 + 7) / 5) (-1) (-5) (5 * (T : ℝ) + 7)
    (((Wq : ℝ) / 2 + 7) / 5) (by positivity) (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)
  have s2 := sim_seg (Wq / 2, -T - (Wq / 2 + 7) / 5) (Wq + 7, -T) 1 (-5)
    (5 * (T : ℝ) + Wq + 7) (((Wq : ℝ) / 2 + 7) / 5) (by positivity) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s3 := sim_seg (Wq + 7, -T) (Wq + 7, 0) 1 0 ((Wq : ℝ) + 7) T hT' (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s4 := sim_seg (Wq + 7, 0) (-7, 0) 0 1 0 ((Wq : ℝ) + 14) (by positivity) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s5 := sim_seg (-7, 0) (-7, -T) (-1) 0 7 T hT' (by push_cast; ring) (by push_cast; ring)
    (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s5.symm⟩
    · exact ⟨_, by simp, s3.symm⟩
    · exact ⟨_, by simp, s4.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s2.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩
    · exact ⟨_, by simp, s4⟩
    · exact ⟨_, by simp, s5⟩

theorem hSet_wl (Hq : ℚ) (hH : 1 < Hq) : HSet (wallLRep (Hq : ℝ)) = (wl Hq hH).set := by
  rw [← VL.hSet]
  simp only [VL.rows, wl, ListRows, List.headD_cons, wallLRep]
  have hH' : (1 : ℝ) < Hq := by exact_mod_cast hH
  have s1 := sim_seg (-7, 0) (0, 0) 0 (-1) 0 7 (by norm_num) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s2 := sim_seg (0, 0) (0, Hq) 1 0 0 Hq (by linarith) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s3 := sim_seg (0, Hq) (-7, Hq - 1) (-1) 7 (7 * (Hq : ℝ)) 1 (by norm_num) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s4 := sim_seg (-7, Hq - 1) (-7, 0) (-1) 0 7 ((Hq : ℝ) - 1) (by linarith) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s4.symm⟩
    · exact ⟨_, by simp, s2.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s3.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩
    · exact ⟨_, by simp, s4⟩

theorem hSet_wr (Wq Hq : ℚ) (hH : 1 < Hq) : HSet (wallRRep (Wq : ℝ) (Hq : ℝ)) = (wr Wq Hq hH).set := by
  rw [← VL.hSet]
  simp only [VL.rows, wr, ListRows, List.headD_cons, wallRRep]
  have hH' : (1 : ℝ) < Hq := by exact_mod_cast hH
  have s1 := sim_seg (Wq, 0) (Wq + 7, 0) 0 (-1) 0 7 (by norm_num) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  have s2 := sim_seg (Wq + 7, 0) (Wq + 7, Hq - 1) 1 0 ((Wq : ℝ) + 7) ((Hq : ℝ) - 1) (by linarith)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s3 := sim_seg (Wq + 7, Hq - 1) (Wq, Hq) 1 7 (7 * (Hq : ℝ) + Wq) 1 (by norm_num)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  have s4 := sim_seg (Wq, Hq) (Wq, 0) (-1) 0 (-(Wq : ℝ)) Hq (by linarith) (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring)
  apply hSet_eq_of_sim
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s2.symm⟩
    · exact ⟨_, by simp, s4.symm⟩
    · exact ⟨_, by simp, s1.symm⟩
    · exact ⟨_, by simp, s3.symm⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, s1⟩
    · exact ⟨_, by simp, s2⟩
    · exact ⟨_, by simp, s3⟩
    · exact ⟨_, by simp, s4⟩

end Pc'

end Hull.Cham
