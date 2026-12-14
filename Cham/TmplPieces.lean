import Cham.TmplTile

/-!
# The pieces of the zero tiling tile `B₀`

Each cell lies in its full cell. Each anchor and each top triangle lies in the two full cells it
was cut from, and every point of a full cell outside the cell lies in one of the anchors or top
triangles cut from it. With the tiling of the grid rectangle by the full cells
(`Cham.TmplTile`) this shows that the pieces have disjoint interiors and fill `B₀`.
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

theorem cell_lt (k : Cell τ.D) : (k 0 : ℕ) < τ.W ∧ (k 1 : ℕ) < τ.H := ⟨(k 0).isLt, (k 1).isLt⟩

theorem cell_sub_full {s r : ℕ} : HSet (τ.cell s r) ⊆ HSet (τ.full s r) := fun _ hy =>
  (mem_cell.1 hy).1

theorem cutLlo_mem {i : Fin τ.nA} : τ.cutLlo i ∈ τ.cell 0 (τ.ar i - 1) ∨ τ.ar i = 0 := by
  rcases Nat.eq_zero_or_pos (τ.ar i) with h | h
  · exact Or.inr h
  · left
    refine List.mem_append_right _ (mem_extra_iff.2 (Or.inl ⟨i, Or.inl ⟨rfl, by omega, rfl⟩⟩))

theorem cutLup_mem {i : Fin τ.nA} : τ.cutLup i ∈ τ.cell 0 (τ.ar i) :=
  List.mem_append_right _ (mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩))

theorem cutRlo_mem {i : Fin τ.nA} (hW : 1 ≤ τ.W) (hi : 1 ≤ τ.ar i) :
    τ.cutRlo i ∈ τ.cell (τ.W - 1) (τ.ar i - 1) :=
  List.mem_append_right _ (mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inr (Or.inl
    ⟨by omega, by omega, rfl⟩))⟩))

theorem cutRup_mem {i : Fin τ.nA} (hW : 1 ≤ τ.W) : τ.cutRup i ∈ τ.cell (τ.W - 1) (τ.ar i) :=
  List.mem_append_right _ (mem_extra_iff.2 (Or.inl ⟨i, Or.inr (Or.inr (Or.inr
    ⟨by omega, rfl, rfl⟩))⟩))

theorem cutTl_mem {j : Fin τ.nT} (hH : 1 ≤ τ.H) (hj : 1 ≤ τ.tc j) :
    τ.cutTl j ∈ τ.cell (τ.tc j - 1) (τ.H - 1) :=
  List.mem_append_right _ (mem_extra_iff.2 (Or.inr ⟨j, Or.inl ⟨by omega, by omega, rfl⟩⟩))

theorem cutTr_mem {j : Fin τ.nT} (hH : 1 ≤ τ.H) : τ.cutTr j ∈ τ.cell (τ.tc j) (τ.H - 1) :=
  List.mem_append_right _ (mem_extra_iff.2 (Or.inr ⟨j, Or.inr ⟨by omega, rfl, rfl⟩⟩))

theorem le_of_mem_hSet {L : RRep} {q : P × ℝ} (hq : q ∈ L) {y : P} (hy : y ∈ HSet L) :
    q.1 ⬝ᵥ y ≤ q.2 := hy q hq

namespace OK

variable (h : τ.OK β γ)
include h

/-- Bounds from the offsets of the seams. -/
theorem nX {r s : ℕ} (hs : s ≤ τ.W) : (s : ℝ) - β ≤ τ.X r s ∧ τ.X r s ≤ s + β := by
  have := abs_le.1 (h.nearX r s hs); constructor <;> linarith

theorem nY {r s : ℕ} (hr : r ≤ τ.H) : (r : ℝ) - β ≤ τ.Y r s ∧ τ.Y r s ≤ r + β := by
  have := abs_le.1 (h.nearY r s hr); constructor <;> linarith

/-! ## Anchors and top triangles in the full cells -/

theorem ancL_sub (i : Fin τ.nA) :
    HSet (τ.ancL i) ⊆ HSet (τ.full 0 (τ.ar i - 1)) ∪ HSet (τ.full 0 (τ.ar i)) := by
  intro y hy
  rw [mem_ancL] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  have ha := h.aL_pos i
  have ha' := h.aL_le i
  have hρ := h.ar_ge i
  have hρ' := h.ar_le i
  have hβ := h.β_lt
  set ρ := τ.ar i
  set a := τ.aL i
  set y0 := τ.Y ρ 0
  -- the anchor is in a thin box
  have hy1 : y0 - 1 / 5 ≤ y 1 := by nlinarith
  have hy2 : y 1 ≤ y0 + 1 / 5 := by nlinarith
  have hy3 : y 0 ≤ 1 / 5000 := by nlinarith
  have e1 := h.nX (r := ρ) (s := 1) (by have := h.W2; omega)
  have e1' := h.nX (r := ρ - 1) (s := 1) (by have := h.W2; omega)
  have e1'' := h.nX (r := ρ + 1) (s := 1) (by have := h.W2; omega)
  have eρ := h.nY (r := ρ) (s := 0) (by omega)
  have eρ' := h.nY (r := ρ - 1) (s := 0) (by omega)
  have eρ'' := h.nY (r := ρ + 1) (s := 0) (by omega)
  have cρ : ((ρ - 1 : ℕ) : ℝ) = ρ - 1 := by rw [Nat.cast_sub hρ]; simp
  push_cast at e1 e1' e1'' eρ eρ''
  rw [cρ] at eρ'
  by_cases hyc : y 1 ≤ y0
  · left
    rw [mem_full]
    have hr1 : ρ - 1 + 1 = ρ := by omega
    simp only [hr1, Nat.zero_add, h.X0]
    refine ⟨h1, by linarith, by linarith, hyc, fun _ hs => absurd hs (by omega), fun _ hs => ?_⟩
    have hl := h.lam_pos ρ 1 hρ (by omega) le_rfl hs
    nlinarith
  · right
    push Not at hyc
    rw [mem_full]
    simp only [Nat.zero_add, h.X0]
    refine ⟨h1, by linarith, hyc.le, by linarith, fun _ hs => absurd hs (by omega), fun hr hs => ?_⟩
    have hl := h.lam_pos (ρ + 1) 1 (by omega) hr le_rfl hs
    nlinarith

theorem ancR_sub (i : Fin τ.nA) :
    HSet (τ.ancR i) ⊆ HSet (τ.full (τ.W - 1) (τ.ar i - 1)) ∪ HSet (τ.full (τ.W - 1) (τ.ar i)) := by
  intro y hy
  rw [mem_ancR] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  have ha := h.aR_pos i
  have ha' := h.aR_le i
  have hρ := h.ar_ge i
  have hρ' := h.ar_le i
  have hβ := h.β_lt
  have hW := h.W2
  set ρ := τ.ar i
  set a := τ.aR i
  set y0 := τ.Y ρ (τ.W - 1)
  have hy1 : y0 - 1 / 5 ≤ y 1 := by nlinarith
  have hy2 : y 1 ≤ y0 + 1 / 5 := by nlinarith
  have hy3 : (τ.W : ℝ) - 1 / 5000 ≤ y 0 := by nlinarith
  have e1 := h.nX (r := ρ) (s := τ.W - 1) (by omega)
  have e1' := h.nX (r := ρ - 1) (s := τ.W - 1) (by omega)
  have eρ := h.nY (r := ρ) (s := τ.W - 1) (by omega)
  have eρ' := h.nY (r := ρ - 1) (s := τ.W - 1) (by omega)
  have eρ'' := h.nY (r := ρ + 1) (s := τ.W - 1) (by omega)
  have cρ : ((ρ - 1 : ℕ) : ℝ) = ρ - 1 := by rw [Nat.cast_sub hρ]; simp
  have cW : ((τ.W - 1 : ℕ) : ℝ) = τ.W - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [cW] at e1 e1'
  rw [cρ] at eρ'
  push_cast at eρ''
  have hW1 : τ.W - 1 + 1 = τ.W := by omega
  by_cases hyc : y 1 ≤ y0
  · left
    rw [mem_full]
    have hr1 : ρ - 1 + 1 = ρ := by omega
    simp only [hr1, hW1, h.XW]
    refine ⟨by linarith, h1, by linarith, hyc, fun hr hs => ?_, fun _ hs => absurd hs (by omega)⟩
    have hl := h.lam_pos (ρ - 1) (τ.W - 1) hr (by omega) hs (by omega)
    have hst := h.stagY (ρ - 1) (τ.W - 1) hr (by omega) hs (by omega)
    have e2 := h.nY (r := ρ - 1) (s := τ.W - 1 - 1) (by omega)
    have hle := h.lam_le (ρ - 1) (τ.W - 1) hr (by omega) hs (by omega)
    rw [cρ] at e2
    nlinarith
  · right
    push Not at hyc
    rw [mem_full]
    simp only [hW1, h.XW]
    refine ⟨by linarith, h1, hyc.le, by linarith, fun hr hs => ?_, fun _ hs => absurd hs (by omega)⟩
    have hl := h.lam_pos ρ (τ.W - 1) hr (by omega) hs (by omega)
    have hst := h.stagY ρ (τ.W - 1) hr (by omega) hs (by omega)
    have hlγ := (h.lγ ρ (τ.W - 1) hr (by omega) hs (by omega)).1
    have := mul_nonneg hl.le (show 0 ≤ y 0 - τ.X ρ (τ.W - 1) -
      (τ.X (ρ - 1) (τ.W - 1) - τ.X ρ (τ.W - 1)) by linarith [h.γ_lt])
    nlinarith

theorem top_sub (j : Fin τ.nT) :
    HSet (τ.top j) ⊆ HSet (τ.full (τ.tc j - 1) (τ.H - 1)) ∪ HSet (τ.full (τ.tc j) (τ.H - 1)) := by
  intro y hy
  rw [mem_top] at hy
  obtain ⟨h1, h2, h3⟩ := hy
  have hg := h.g_gt j
  have hg' := h.g_lt j
  have hc := h.tc_ge j
  have hc' := h.tc_lt j
  have hβ := h.β_lt
  have hH := h.H3
  set c := τ.tc j
  set g := τ.g j
  set xs := τ.X (τ.H - 1) c
  have ex := h.nX (r := τ.H - 1) (s := c) (by omega)
  have ex' := h.nX (r := τ.H - 1) (s := c - 1) (by omega)
  have ex'' := h.nX (r := τ.H - 1) (s := c + 1) (by omega)
  have cc : ((c - 1 : ℕ) : ℝ) = c - 1 := by rw [Nat.cast_sub hc]; simp
  have cH : ((τ.H - 1 : ℕ) : ℝ) = τ.H - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [cc] at ex'
  push_cast at ex''
  have hH1 : τ.H - 1 + 1 = τ.H := by omega
  have hy1 : (τ.H : ℝ) - 1 / 5 ≤ y 1 := by nlinarith
  by_cases hyc : y 0 ≤ xs
  · left
    rw [mem_full]
    have hc1 : c - 1 + 1 = c := by omega
    simp only [hc1, hH1, h.YH, lt_self_iff_false, IsEmpty.forall_iff, and_true]
    have ey := h.nY (r := τ.H - 1) (s := c - 1) (by omega)
    rw [cH] at ey
    have hx0 : τ.X (τ.H - 1) (c - 1) ≤ y 0 := by nlinarith
    refine ⟨hx0, hyc, by linarith, h1, fun hr hs => ?_⟩
    have hl := h.lam_pos (τ.H - 1) (c - 1) hr (by omega) hs (by omega)
    have e2 := h.nY (r := τ.H - 1) (s := c - 1 - 1) (by omega)
    rw [cH] at e2
    have := mul_nonneg hl.le (sub_nonneg.2 hx0)
    nlinarith
  · right
    push Not at hyc
    rw [mem_full]
    simp only [hH1, h.YH, lt_self_iff_false, IsEmpty.forall_iff, and_true]
    have ey := h.nY (r := τ.H - 1) (s := c) (by omega)
    rw [cH] at ey
    refine ⟨hyc.le, by nlinarith, by linarith, h1, fun hr hs => ?_⟩
    have hl := h.lam_pos (τ.H - 1) c hr (by omega) hs (by omega)
    have e2 := h.nY (r := τ.H - 1) (s := c - 1) (by omega)
    rw [cH] at e2
    nlinarith

/-- A point of a full cell outside the cell is in an anchor or a top triangle cut from it. -/
theorem full_sub {s r : ℕ} {y : P} (hy : y ∈ HSet (τ.full s r)) :
    y ∈ HSet (τ.cell s r) ∨ (∃ i, y ∈ HSet (τ.ancL i) ∧ (s = 0 ∧ (τ.ar i = r + 1 ∨ τ.ar i = r))) ∨
      (∃ i, y ∈ HSet (τ.ancR i) ∧ (s + 1 = τ.W ∧ (τ.ar i = r + 1 ∨ τ.ar i = r))) ∨
      (∃ j, y ∈ HSet (τ.top j) ∧ (r + 1 = τ.H ∧ (τ.tc j = s + 1 ∨ τ.tc j = s))) := by
  by_cases hall : ∀ q ∈ τ.extra s r, q.1 ⬝ᵥ y ≤ q.2
  · exact Or.inl (mem_cell.2 ⟨hy, hall⟩)
  push Not at hall
  obtain ⟨q, hq, hlt⟩ := hall
  have hy' := hy
  rw [mem_full] at hy'
  obtain ⟨y1, y2, y3, y4, -, -⟩ := hy'
  rcases mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, hj⟩
  · have ha := h.aL_pos i
    have ha' := h.aR_pos i
    rcases hi with ⟨rfl, hr, rfl⟩ | ⟨rfl, hr, rfl⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩
    · right; left
      refine ⟨i, ?_, rfl, Or.inl hr⟩
      simp only [cutLlo, dot_vec] at hlt
      rw [h.X0] at y1
      rw [← hr] at y4
      have := mul_nonneg ha.le (sub_nonneg.2 y4)
      rw [mem_ancL]
      refine ⟨y1, by linarith, by linarith⟩
    · right; left
      refine ⟨i, ?_, rfl, Or.inr hr⟩
      simp only [cutLup, dot_vec] at hlt
      rw [h.X0] at y1
      rw [← hr] at y3
      have := mul_nonneg ha.le (sub_nonneg.2 y3)
      rw [mem_ancL]
      refine ⟨y1, by linarith, by linarith⟩
    · right; right; left
      refine ⟨i, ?_, hs, Or.inl hr⟩
      obtain rfl : s = τ.W - 1 := by omega
      simp only [cutRlo, dot_vec] at hlt
      rw [hs, h.XW] at y2
      rw [← hr] at y4
      have := mul_nonneg ha'.le (sub_nonneg.2 y4)
      rw [mem_ancR]
      refine ⟨y2, by linarith, by linarith⟩
    · right; right; left
      refine ⟨i, ?_, hs, Or.inr hr⟩
      obtain rfl : s = τ.W - 1 := by omega
      simp only [cutRup, dot_vec] at hlt
      rw [hs, h.XW] at y2
      rw [← hr] at y3
      have := mul_nonneg ha'.le (sub_nonneg.2 y3)
      rw [mem_ancR]
      refine ⟨y2, by linarith, by linarith⟩
  · have hg := h.g_gt j
    rcases hj with ⟨hr, hs, rfl⟩ | ⟨hr, hs, rfl⟩
    · right; right; right
      refine ⟨j, ?_, hr, Or.inl hs⟩
      simp only [cutTl, dot_vec] at hlt
      rw [hr, h.YH] at y4
      obtain rfl : r = τ.H - 1 := by omega
      rw [← hs] at y2
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ τ.g j) (sub_nonneg.2 y2)
      rw [mem_top]
      refine ⟨y4, by linarith, by linarith⟩
    · right; right; right
      refine ⟨j, ?_, hr, Or.inr hs⟩
      simp only [cutTr, dot_vec] at hlt
      rw [hr, h.YH] at y4
      obtain rfl : r = τ.H - 1 := by omega
      rw [← hs] at y1
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ τ.g j) (sub_nonneg.2 y1)
      rw [mem_top]
      refine ⟨y4, by linarith, by linarith⟩

end OK

end Tmpl

end

end Hull.Cham
