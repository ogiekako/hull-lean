import Per.PT

/-!
# The template pieces cover the pocket

Below the grid a point of the pocket is in the lower filler, right of it in the right filler, and
in the grid square in a full cell (`GridOK.cover_rect`). A point of a full cell that violates one
of its extra cuts lies in the piece cut out there: an anchor, a plug or a cut triangle (`cover`).
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

namespace PT

/-- The conditions on the template used for covering. -/
structure CoverOK (π : PT) (β : ℝ) : Prop where
  grid : GridOK π.g β
  sq : π.g.W = π.g.H
  nT : π.g.nT = 0
  aL_pos : ∀ i, 0 < π.g.aL i
  aR_pos : ∀ i, 0 < π.g.aR i
  sg_pos : ∀ b, 0 < π.sg b
  gL_pos : ∀ c, 0 ≤ π.gL c
  gR_pos : ∀ c, 0 ≤ π.gR c
  fL_pos : ∀ c, 0 ≤ π.fL c
  fR_pos : ∀ c, 0 ≤ π.fR c

variable {π : PT} {β : ℝ}

theorem not_mem_hSet {L : RRep} {y : P} (h : y ∉ HSet L) : ∃ q ∈ L, q.2 < q.1 ⬝ᵥ y := by
  by_contra hc
  push Not at hc
  exact h hc

namespace CoverOK

variable (h : π.CoverOK β)
include h

theorem N_eq_H : π.N = π.H := by simp only [N, H, h.sq]

/-- A point of the full cell `(s, r)` outside its extra cuts lies in an extra piece. -/
theorem mem_extra_piece {s r : ℕ} {y : P} (hy : y ∈ HSet (π.g.full s r)) {q : P × ℝ}
    (hq : q ∈ π.g.extra s r ++ π.extraP s r) (hv : q.2 < q.1 ⬝ᵥ y) : ∃ k, y ∈ HSet (π.L0 k) := by
  have hf := Tmpl.mem_full.1 hy
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hf
  rcases List.mem_append.1 hq with hq | hq
  · rcases Tmpl.mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, -⟩
    · rcases hi with ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩
      · -- lower cut of a left anchor
        refine ⟨.ancL i, Tmpl.mem_ancL.2 ?_⟩
        simp only [Tmpl.cutLlo, dot_vec] at hv
        subst hs
        rw [h.grid.X0] at h1
        have ha := h.aL_pos i
        have : y 1 ≤ π.g.Y (π.g.ar i) 0 := by rw [hr]; exact h4
        refine ⟨h1, by linarith, ?_⟩
        nlinarith
      · refine ⟨.ancL i, Tmpl.mem_ancL.2 ?_⟩
        simp only [Tmpl.cutLup, dot_vec] at hv
        subst hs
        rw [h.grid.X0] at h1
        have ha := h.aL_pos i
        have : π.g.Y (π.g.ar i) 0 ≤ y 1 := by rw [hr]; exact h3
        refine ⟨h1, ?_, by linarith⟩
        nlinarith
      · refine ⟨.ancR i, Tmpl.mem_ancR.2 ?_⟩
        simp only [Tmpl.cutRlo, dot_vec] at hv
        have hW : π.g.X r (s + 1) = π.g.W := by rw [hs]; exact h.grid.XW r
        have hs' : s = π.g.W - 1 := by omega
        rw [hW] at h2
        have ha := h.aR_pos i
        have : y 1 ≤ π.g.Y (π.g.ar i) (π.g.W - 1) := by rw [hr, ← hs']; exact h4
        refine ⟨h2, by linarith, ?_⟩
        nlinarith
      · refine ⟨.ancR i, Tmpl.mem_ancR.2 ?_⟩
        simp only [Tmpl.cutRup, dot_vec] at hv
        have hW : π.g.X r (s + 1) = π.g.W := by rw [hs]; exact h.grid.XW r
        have hs' : s = π.g.W - 1 := by omega
        rw [hW] at h2
        have ha := h.aR_pos i
        have : π.g.Y (π.g.ar i) (π.g.W - 1) ≤ y 1 := by rw [hr, ← hs']; exact h3
        refine ⟨h2, ?_, by linarith⟩
        nlinarith
    · have := j.2; have := h.nT; omega
  · rcases mem_extraP_iff.1 hq with ⟨b, e, hr, hs, rfl⟩ | ⟨c, hc⟩
    · refine ⟨.plug b e, mem_plug.2 ?_⟩
      simp only [slot, dot_vec] at hv
      subst hr
      rw [h.grid.Y0] at h3
      have : π.g.X 0 (s + 1) = π.px b e := by rw [px, hs]
      rw [this] at h2
      exact ⟨h3, h2, by linarith⟩
    · have hH : π.g.Y (r + 1) s = π.H := by
        rcases hc with ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ <;> rw [hr, h.grid.YH] <;> rfl
      rw [hH] at h4
      have hXT : ∀ s', π.g.X r s' = π.XT s' := by
        intro s'
        rcases hc with ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ <;>
          simp only [XT, show r = π.g.H - 1 by omega]
      rw [hXT] at h1 h2
      have hg := h.gL_pos c
      have hf := h.fL_pos c
      have hg' := h.gR_pos c
      have hf' := h.fR_pos c
      rcases hc with ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩
      · have e : π.cc c - 1 = s + 1 := by omega
        simp only [cutLo, dot_vec] at hv
        rw [e] at hv
        refine ⟨.triL c, mem_triL.2 ⟨h4, ?_, ?_⟩⟩ <;> rw [e]
        · nlinarith [mul_nonneg hg (sub_nonneg.2 h2), mul_nonneg hf (sub_nonneg.2 h2)]
        · linarith
      · have e : π.cc c - 1 = s := by omega
        simp only [cutLi, dot_vec] at hv
        rw [e] at hv
        refine ⟨.triL c, mem_triL.2 ⟨h4, ?_, ?_⟩⟩ <;> rw [e]
        · linarith
        · nlinarith [mul_nonneg hf (sub_nonneg.2 h1), mul_nonneg hg (sub_nonneg.2 h1)]
      · simp only [cutRi, dot_vec] at hv
        rw [← hs] at h2
        refine ⟨.triR c, mem_triR.2 ⟨h4, ?_, ?_⟩⟩
        · linarith
        · nlinarith [mul_nonneg hf' (sub_nonneg.2 h2), mul_nonneg hg' (sub_nonneg.2 h2)]
      · simp only [cutRo, dot_vec] at hv
        rw [← hs] at h1
        refine ⟨.triR c, mem_triR.2 ⟨h4, ?_, ?_⟩⟩
        · nlinarith [mul_nonneg hf' (sub_nonneg.2 h1), mul_nonneg hg' (sub_nonneg.2 h1)]
        · linarith

/-- **The template pieces cover the pocket.** -/
theorem cover {y : P} (hy : y ∈ HSet π.pocket) : ∃ k, y ∈ HSet (π.L0 k) := by
  obtain ⟨h0, h1, h2⟩ := mem_pocket.1 hy
  by_cases hb : y 1 ≤ 0
  · exact ⟨.fLow, mem_fLow.2 ⟨h0, hb, h2⟩⟩
  by_cases hr : π.N ≤ y 0
  · exact ⟨.fRight, mem_fRight.2 ⟨hr, h1, h2⟩⟩
  push Not at hb hr
  have hy' : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
  have hNH := h.N_eq_H
  obtain ⟨s, hs, r, hrH, hmem⟩ := h.grid.cover_rect (x := y 0) (y := y 1) h0
    (by simpa [N] using hr.le) hb.le (by have := hNH ▸ h1; simpa [H] using this)
  rw [← hy'] at hmem
  by_cases hc : y ∈ HSet (π.cell s r)
  · refine ⟨.cell (mk2 (D := π.g.D) ⟨s, hs⟩ ⟨r, hrH⟩), ?_⟩
    simpa [L0, mk2] using hc
  · obtain ⟨q, hq, hv⟩ := not_mem_hSet hc
    have hq' : q ∈ π.g.full s r ∨ q ∈ π.g.extra s r ++ π.extraP s r := by
      simp only [cell, Tmpl.cell, List.mem_append] at hq
      rcases hq with (hq | hq) | hq
      · exact Or.inl hq
      · exact Or.inr (List.mem_append_left _ hq)
      · exact Or.inr (List.mem_append_right _ hq)
    rcases hq' with hq' | hq'
    · exact absurd (hmem q hq') (not_le.2 hv)
    · exact h.mem_extra_piece hmem hq' hv

end CoverOK

end PT

end

end Hull.Per
