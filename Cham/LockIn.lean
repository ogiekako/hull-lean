import Cham.Den
import Cham.TriContact

/-!
# The integer representation of the zero tiling for the lock

The lock is applied to the rows of the edges of the vertex lists of the zero tiling, scaled to
integers by `D₁²`.
-/

namespace Hull.Cham

open Matrix Set

/-- Every row of a vertex list is the row of a pair of its vertices. -/
theorem VL.mem_rows (V : VL) {q : P × ℝ} (hq : q ∈ V.rows) :
    ∃ a ∈ V.L, ∃ b ∈ V.L, q = segRow (qp a.1) (qp b.1) := by
  obtain ⟨i, hi, rfl⟩ := (mem_listRows (f := qp) V.L q).1 hq
  refine ⟨_, List.getElem_mem hi, ?_⟩
  split_ifs with h'
  · exact ⟨_, List.getElem_mem h', rfl⟩
  · obtain ⟨a, l, hl⟩ : ∃ a l, V.L = a :: l := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by have := V.len; omega))
    refine ⟨a, by rw [hl]; exact List.mem_cons_self, ?_⟩
    have : V.L.headD ((0, 0), 0) = a := by rw [hl]; rfl
    rw [this]

theorem real_int_of_den {D : ℕ} {x : ℚ} {z : ℤ} (h : (D : ℚ) * x = z) : (D : ℝ) * (x : ℝ) = z := by
  exact_mod_cast h

theorem segRow_qp0 (a b : ℚ × ℚ) : (segRow (qp a) (qp b)).1 0 = ((b.2 - a.2 : ℚ) : ℝ) := by
  simp [segRow]

theorem segRow_qp1 (a b : ℚ × ℚ) : (segRow (qp a) (qp b)).1 1 = ((-(b.1 - a.1) : ℚ) : ℝ) := by
  simp [segRow]

theorem segRow_qp2 (a b : ℚ × ℚ) :
    (segRow (qp a) (qp b)).2 = (((b.2 - a.2) * a.1 + -(b.1 - a.1) * a.2 : ℚ) : ℝ) := by
  simp only [segRow, dot_two, cons_val_zero, cons_val_one, qp0, qp1]; push_cast; ring

/-- Rows of pairs of vertices over `D` are integral over `D²`. -/
theorem integral_segRow {D : ℕ} {a b : ℚ × ℚ} (ha1 : Den D a.1) (ha2 : Den D a.2) (hb1 : Den D b.1)
    (hb2 : Den D b.2) : Integral ((D ^ 2 : ℕ) : ℝ) (segRow (qp a) (qp b)) := by
  obtain ⟨x1, ex1⟩ := ha1; obtain ⟨x2, ex2⟩ := ha2
  obtain ⟨y1, ey1⟩ := hb1; obtain ⟨y2, ey2⟩ := hb2
  refine ⟨fun c => ?_, ?_⟩
  · fin_cases c
    · refine ⟨D * (y2 - x2), ?_⟩
      show _ * (segRow (qp a) (qp b)).1 0 = _
      rw [segRow_qp0]
      refine real_int_of_den ?_
      push_cast; rw [← ey2, ← ex2]; ring
    · refine ⟨D * (x1 - y1), ?_⟩
      show _ * (segRow (qp a) (qp b)).1 1 = _
      rw [segRow_qp1]
      refine real_int_of_den ?_
      push_cast; rw [← ey1, ← ex1]; ring
  · refine ⟨(y2 - x2) * x1 - (y1 - x1) * x2, ?_⟩
    rw [segRow_qp2]
    refine real_int_of_den ?_
    push_cast; rw [← ey2, ← ex2, ← ey1, ← ex1]; ring

namespace Lay

open Sig

variable {S : Sys} {n : ℕ}

/-- The rows of the zero tiling used for the lock. -/
noncomputable def vrows (hW : WF S n) (k : Pc (tmpl S n)) : RRep := (tmplV hW k).rows

/-- The scale of the integer rows. -/
def Dq (S : Sys) (n : ℕ) : ℕ := D₁ S n ^ 2

/-- The bound on the integer normals. -/
def M₀ (S : Sys) (n : ℕ) : ℕ := Dq S n * (2 * R₁ S n)

theorem hSet_vrows (hW : WF S n) (k : Pc (tmpl S n)) :
    HSet (vrows hW k) = HSet ((tmpl S n).L0 k) := by
  rw [vrows, VL.hSet, hSet_L0]

theorem vrows_integral (hW : WF S n) (k : Pc (tmpl S n)) :
    ∀ q ∈ vrows hW k, Integral (Dq S n : ℝ) q := by
  intro q hq
  obtain ⟨a, ha, b, hb, rfl⟩ := VL.mem_rows _ hq
  obtain ⟨⟨a1, -⟩, ⟨a2, -⟩⟩ := vc_tmpl hW k a ha
  obtain ⟨⟨b1, -⟩, ⟨b2, -⟩⟩ := vc_tmpl hW k b hb
  exact integral_segRow a1 a2 b1 b2

theorem vrows_bound (hW : WF S n) (k : Pc (tmpl S n)) :
    ∀ q ∈ vrows hW k, ∀ c, |(Dq S n : ℝ) * q.1 c| ≤ M₀ S n := by
  intro q hq c
  obtain ⟨a, ha, b, hb, rfl⟩ := VL.mem_rows _ hq
  obtain ⟨⟨-, a1⟩, ⟨-, a2⟩⟩ := vc_tmpl hW k a ha
  obtain ⟨⟨-, b1⟩, ⟨-, b2⟩⟩ := vc_tmpl hW k b hb
  have hD : (0 : ℝ) ≤ Dq S n := by positivity
  have r1 : |(a.1.1 : ℝ)| ≤ R₁ S n := by exact_mod_cast a1
  have r2 : |(a.1.2 : ℝ)| ≤ R₁ S n := by exact_mod_cast a2
  have r3 : |(b.1.1 : ℝ)| ≤ R₁ S n := by exact_mod_cast b1
  have r4 : |(b.1.2 : ℝ)| ≤ R₁ S n := by exact_mod_cast b2
  have hM : (M₀ S n : ℝ) = Dq S n * (2 * R₁ S n) := by unfold M₀; push_cast; ring
  rw [hM, abs_mul, abs_of_nonneg hD]
  apply mul_le_mul_of_nonneg_left _ hD
  fin_cases c
  · show |(segRow (qp a.1) (qp b.1)).1 0| ≤ _
    rw [segRow_qp0]; push_cast
    exact (abs_sub _ _).trans (by linarith)
  · show |(segRow (qp a.1) (qp b.1)).1 1| ≤ _
    rw [segRow_qp1]; push_cast; rw [abs_neg]
    exact (abs_sub _ _).trans (by linarith)

theorem vrows_ne (hW : WF S n) (k : Pc (tmpl S n)) : (HSet (vrows hW k)).Nonempty := by
  rw [vrows, VL.hSet]
  obtain ⟨a, l, hl⟩ : ∃ a l, (tmplV hW k).L = a :: l := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (by have := (tmplV hW k).len; omega))
  exact ⟨_, (tmplV hW k).mem_set (a := a) (by rw [hl]; exact List.mem_cons_self)⟩

/-- The pieces as indexed by `Fin N`. -/
noncomputable def eP (S : Sys) (n : ℕ) : Fin (Fintype.card (Pc (tmpl S n))) ≃ Pc (tmpl S n) :=
  (Fintype.equivFin (Pc (tmpl S n))).symm

/-- **The integer representation of the zero tiling.** -/
noncomputable def Kz (hW : WF S n) : Fin (Fintype.card (Pc (tmpl S n))) → HRep :=
  intRep (eP S n) (vrows hW) (Dq S n)

theorem Dq_pos (hW : WF S n) : (0 : ℝ) < Dq S n := by
  have := D₁_pos hW; unfold Dq; positivity

theorem kset_Kz (hW : WF S n) (i : Fin (Fintype.card (Pc (tmpl S n)))) :
    Kset (Kz hW) i = (tmplV hW (eP S n i)).set := by
  rw [Kz, kset_intRep _ _ (Dq_pos hW) (vrows_integral hW) (vrows_ne hW), vrows, VL.hSet]

theorem nBound_Kz (hW : WF S n) : NBound (Kz hW) (M₀ S n) :=
  nBound_intRep _ _ (vrows_integral hW) (vrows_bound hW)

theorem hSet_place_congr {ι : Type*} {L L' : ι → RRep} (h : ∀ k, HSet (L k) = HSet (L' k))
    (t : ι → P) (k : ι) : HSet (place L t k) = HSet (place L' t k) := by
  rw [place, place, hSet_shift, hSet_shift, h]

theorem unique_Kz (hW : WF S n) : Unique (Kz hW) ((eP S n).symm .base) := by
  refine unique_intRep (eP S n) (vrows hW) (Dq_pos hW) (vrows_integral hW) (vrows_ne hW) .base ?_
  intro t hd hU hb
  have e := hSet_place_congr (hSet_vrows hW) t
  refine Tmpl.unique (tmpl_OK hW) (t := t) ?_ ?_ hb
  · intro i j hij
    rw [← e, ← e]; exact hd i j hij
  · have : Union (place (tmpl S n).L0 t) = Union (place (vrows hW) t) := by
      unfold Union; simp only [e]
    rw [this]; exact hU

end Lay

end Hull.Cham
