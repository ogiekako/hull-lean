import Per.RigFace

/-!
# A census of the template rows

Every row of every piece of the upper pocket template has one of finitely many kinds (`Tg`), with
a normal given by the kind (`Tg.nrm`). For the sloping kinds the piece and the row are determined
(`Tg.Info`). The uniqueness of mates in the rigidity argument reduces to a comparison of normals.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-- The kinds of template rows. Junction rows are indexed by the junction `(r, s)`. -/
inductive Tg (π : PT) where
  | ax (v : Fin 4)
  | hyp
  | bl (r s : ℕ)
  | tr (r s : ℕ)
  | cLlo (i : Fin π.g.nA)
  | cLup (i : Fin π.g.nA)
  | cRlo (i : Fin π.g.nA)
  | cRup (i : Fin π.g.nA)
  | aLlo (i : Fin π.g.nA)
  | aLup (i : Fin π.g.nA)
  | aRlo (i : Fin π.g.nA)
  | aRup (i : Fin π.g.nA)
  | slot (b : Fin π.nB)
  | plg (b : Fin π.nB)
  | cLi (c : Fin π.nC)
  | cLo (c : Fin π.nC)
  | cRi (c : Fin π.nC)
  | cRo (c : Fin π.nC)
  | tLi (c : Fin π.nC)
  | tLo (c : Fin π.nC)
  | tRi (c : Fin π.nC)
  | tRo (c : Fin π.nC)

namespace Tg

variable {π : PT}

/-- The axis normals. -/
def axv : Fin 4 → P := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- The normal of a kind. -/
def nrm : Tg π → P
  | .ax v => axv v
  | .hyp => ![12, -5]
  | .bl r s => ![-π.g.lam r s, -1]
  | .tr r s => ![π.g.lam r s, 1]
  | .cLlo i => ![-1, π.g.aL i]
  | .cLup i => ![-1, -π.g.aL i]
  | .cRlo i => ![1, π.g.aR i]
  | .cRup i => ![1, -π.g.aR i]
  | .aLlo i => ![1, -π.g.aL i]
  | .aLup i => ![1, π.g.aL i]
  | .aRlo i => ![-1, -π.g.aR i]
  | .aRup i => ![-1, π.g.aR i]
  | .slot b => ![π.sg b, -1]
  | .plg b => ![-π.sg b, 1]
  | .cLi c => ![-π.gL c, 1]
  | .cLo c => ![π.fL c, 1]
  | .cRi c => ![π.gR c, 1]
  | .cRo c => ![-π.fR c, 1]
  | .tLi c => ![π.gL c, -1]
  | .tLo c => ![-π.fL c, -1]
  | .tRi c => ![-π.gR c, -1]
  | .tRo c => ![π.fR c, -1]

/-- What a sloping kind says about its piece and row. -/
def Info (j : PPc π) (q : P × ℝ) : Tg π → Prop
  | .ax _ => True
  | .hyp => (j = .fLow ∨ j = .fRight) ∧ q = (![12, -5], 12 * π.N)
  | .bl r s => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = s ∧ (k 1 : ℕ) = r ∧ 1 ≤ r ∧ 1 ≤ s ∧
      q = π.g.BL s r
  | .tr r s => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) + 1 = s ∧ (k 1 : ℕ) + 1 = r ∧
      r < π.g.H ∧ s < π.g.W ∧ q = π.g.TR (k 0) (k 1)
  | .cLlo i => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) + 1 = π.g.ar i ∧
      q = π.g.cutLlo i
  | .cLup i => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) = π.g.ar i ∧
      q = π.g.cutLup i
  | .cRlo i => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) + 1 = π.g.W ∧ (k 1 : ℕ) + 1 = π.g.ar i ∧
      q = π.g.cutRlo i
  | .cRup i => ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) + 1 = π.g.W ∧ (k 1 : ℕ) = π.g.ar i ∧
      q = π.g.cutRup i
  | .aLlo i => j = .ancL i ∧ q = (![1, -π.g.aL i], -(π.g.aL i * (π.g.Y (π.g.ar i) 0 - 1 / 5)))
  | .aLup i => j = .ancL i ∧ q = (![1, π.g.aL i], π.g.aL i * (π.g.Y (π.g.ar i) 0 + 1 / 5))
  | .aRlo i => j = .ancR i ∧
      q = (![-1, -π.g.aR i], -π.g.W - π.g.aR i * (π.g.Y (π.g.ar i) (π.g.W - 1) - 1 / 5))
  | .aRup i => j = .ancR i ∧
      q = (![-1, π.g.aR i], -π.g.W + π.g.aR i * (π.g.Y (π.g.ar i) (π.g.W - 1) + 1 / 5))
  | .slot b => ∃ e, ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) = π.sc b e ∧ (k 1 : ℕ) = 0 ∧
      q = π.slot b e
  | .plg b => ∃ e, j = .plug b e ∧ q = (![-π.sg b, 1], -(π.sg b * π.px b e) + π.pl)
  | .cLi c => ∃ k : Cell π.g.D, j = .cell k ∧ (k 1 : ℕ) + 1 = π.g.H ∧ π.cc c = (k 0 : ℕ) + 1 ∧
      q = π.cutLi c
  | .cLo c => ∃ k : Cell π.g.D, j = .cell k ∧ (k 1 : ℕ) + 1 = π.g.H ∧ π.cc c = (k 0 : ℕ) + 2 ∧
      q = π.cutLo c
  | .cRi c => ∃ k : Cell π.g.D, j = .cell k ∧ (k 1 : ℕ) + 1 = π.g.H ∧ π.cc c = (k 0 : ℕ) ∧
      q = π.cutRi c
  | .cRo c => ∃ k : Cell π.g.D, j = .cell k ∧ (k 1 : ℕ) + 1 = π.g.H ∧ π.cc c + 1 = (k 0 : ℕ) ∧
      q = π.cutRo c
  | .tLi c => j = .triL c ∧ q = (![π.gL c, -1], π.gL c * π.XT (π.cc c - 1) - π.H + π.dL c)
  | .tLo c => j = .triL c ∧ q = (![-π.fL c, -1], -(π.fL c * π.XT (π.cc c - 1)) - π.H + π.dL c)
  | .tRi c => j = .triR c ∧ q = (![-π.gR c, -1], -(π.gR c * π.XT (π.cc c + 1)) - π.H + π.dR c)
  | .tRo c => j = .triR c ∧ q = (![π.fR c, -1], π.fR c * π.XT (π.cc c + 1) - π.H + π.dR c)

end Tg

open Tg

/-- **The census.** Every template row has a kind. -/
theorem census {π : PT} (hT : π.g.nT = 0) {j : PPc π} {q : P × ℝ} (hq : q ∈ π.L0 j) :
    ∃ T : Tg π, q.1 = T.nrm ∧ T.Info j q := by
  cases j with
  | fLow =>
    simp only [PT.L0, PT.fLow, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 1, by simp [nrm, axv], trivial⟩
    · exact ⟨.ax 2, by simp [nrm, axv], trivial⟩
    · exact ⟨.hyp, rfl, Or.inl rfl, rfl⟩
  | fRight =>
    simp only [PT.L0, PT.fRight, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 1, by simp [nrm, axv], trivial⟩
    · exact ⟨.ax 2, by simp [nrm, axv], trivial⟩
    · exact ⟨.hyp, rfl, Or.inr rfl, rfl⟩
  | ancL i =>
    simp only [PT.L0, Tmpl.ancL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 1, by simp [nrm, axv], trivial⟩
    · exact ⟨.aLlo i, rfl, rfl, rfl⟩
    · exact ⟨.aLup i, rfl, rfl, rfl⟩
  | ancR i =>
    simp only [PT.L0, Tmpl.ancR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 0, by simp [nrm, axv], trivial⟩
    · exact ⟨.aRlo i, rfl, rfl, rfl⟩
    · exact ⟨.aRup i, rfl, rfl, rfl⟩
  | plug b e =>
    simp only [PT.L0, PT.plug, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 3, by simp [nrm, axv], trivial⟩
    · exact ⟨.ax 0, by simp [nrm, axv], trivial⟩
    · exact ⟨.plg b, rfl, e, rfl, rfl⟩
  | triL c =>
    simp only [PT.L0, PT.triL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 2, by simp [nrm, axv], trivial⟩
    · exact ⟨.tLi c, rfl, rfl, rfl⟩
    · exact ⟨.tLo c, rfl, rfl, rfl⟩
  | triR c =>
    simp only [PT.L0, PT.triR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨.ax 2, by simp [nrm, axv], trivial⟩
    · exact ⟨.tRi c, rfl, rfl, rfl⟩
    · exact ⟨.tRo c, rfl, rfl, rfl⟩
  | cell k =>
    simp only [PT.L0, PT.cell, Tmpl.cell, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · simp only [Tmpl.full, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ite_nil_right] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | ⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩
      · exact ⟨.ax 1, by simp [nrm, axv], trivial⟩
      · exact ⟨.ax 0, by simp [nrm, axv], trivial⟩
      · exact ⟨.ax 3, by simp [nrm, axv], trivial⟩
      · exact ⟨.ax 2, by simp [nrm, axv], trivial⟩
      · exact ⟨.bl (k 1) (k 0), rfl, k, rfl, rfl, rfl, h1, h2, rfl⟩
      · exact ⟨.tr ((k 1 : ℕ) + 1) ((k 0 : ℕ) + 1), rfl, k, rfl, rfl, rfl, h1, h2, rfl⟩
    · rcases Tmpl.mem_extra_iff.1 hq with ⟨i, h | h | h | h⟩ | ⟨jt, _⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cLlo i, rfl, k, rfl, h1, h2.symm, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cLup i, rfl, k, rfl, h1, h2.symm, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cRlo i, rfl, k, rfl, h1, h2.symm, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cRup i, rfl, k, rfl, h1, h2.symm, rfl⟩
      · have := jt.2; omega
    · rcases PT.mem_extraP_iff.1 hq with ⟨b, e, h1, h2, rfl⟩ | ⟨c, h | h | h | h⟩
      · exact ⟨.slot b, rfl, e, k, rfl, h2.symm, h1, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cLo c, rfl, k, rfl, h1, h2, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cLi c, rfl, k, rfl, h1, h2, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cRi c, rfl, k, rfl, h1, h2, rfl⟩
      · obtain ⟨h1, h2, rfl⟩ := h
        exact ⟨.cRo c, rfl, k, rfl, h1, h2, rfl⟩

end

end Hull.Per
