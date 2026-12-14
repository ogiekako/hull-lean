import Cham.Glue

/-!
# Shrunken templates inside the output pieces

A template piece `HSet L` with a margin `r` at `c` (every row holds at `c` with slack `r` times the
`ℓ¹` norm of its normal), scaled about `c` by `1 - s`, lies in the erosion of `HSet L` by `s r`
(`shrink_sub_erode`). If every row of an output piece holds on that erosion (`Close`), the shrunken
template lies in the output piece (`shrink_sub`). Shrinking and translating keep the normals of the
rows. This is the replacement of the placed pieces by shrunken flat templates in `lem:perlock`.
-/

namespace Hull.Per

open Hull.Cham Set Matrix

noncomputable section

/-- The `ℓ¹` norm of a normal. -/
def wt (n : P) : ℝ := |n 0| + |n 1|

theorem wt_nonneg (n : P) : 0 ≤ wt n := by unfold wt; positivity

/-- Scale the half-planes about `c` by the factor `1 - s`. -/
def _root_.Hull.Cham.RRep.shrink (L : RRep) (c : P) (s : ℝ) : RRep :=
  L.map fun q => (q.1, (1 - s) * q.2 + s * (q.1 ⬝ᵥ c))

/-- Move every half-plane inwards by `δ` times the `ℓ¹` norm of its normal. -/
def _root_.Hull.Cham.RRep.erode (L : RRep) (δ : ℝ) : RRep := L.map fun q => (q.1, q.2 - δ * wt q.1)

/-- Every row holds at `c` with slack `r`. -/
def Margin (L : RRep) (c : P) (r : ℝ) : Prop := ∀ q ∈ L, q.1 ⬝ᵥ c + r * wt q.1 ≤ q.2

/-- Every row of `L'` holds on the erosion of `HSet L` by `δ`. -/
def Close (L L' : RRep) (δ : ℝ) : Prop := HSet (L.erode δ) ⊆ HSet L'

theorem mem_shrink {L : RRep} {c : P} {s : ℝ} {q' : P × ℝ} :
    q' ∈ L.shrink c s ↔ ∃ q ∈ L, q' = (q.1, (1 - s) * q.2 + s * (q.1 ⬝ᵥ c)) := by
  simp only [RRep.shrink, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩⟩

theorem mem_erode {L : RRep} {δ : ℝ} {q' : P × ℝ} :
    q' ∈ L.erode δ ↔ ∃ q ∈ L, q' = (q.1, q.2 - δ * wt q.1) := by
  simp only [RRep.erode, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩⟩

/-- The scaled set is the image of the template under `x ↦ c + (1 - s) (x - c)`. -/
theorem hSet_shrink {L : RRep} {c : P} {s : ℝ} (hs : s < 1) :
    HSet (L.shrink c s) = (fun x => c + (1 - s) • (x - c)) '' HSet L := by
  have h1 : 0 < 1 - s := by linarith
  ext y
  constructor
  · intro hy
    refine ⟨c + (1 - s)⁻¹ • (y - c), ?_, ?_⟩
    · intro q hq
      have := hy _ (mem_shrink.2 ⟨q, hq, rfl⟩)
      rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      simp only at this
      have e : (1 - s)⁻¹ * (q.1 ⬝ᵥ y - q.1 ⬝ᵥ c) ≤ q.2 - q.1 ⬝ᵥ c := by
        rw [inv_mul_le_iff₀ h1]; linarith
      linarith
    · simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
      abel
  · rintro ⟨x, hx, rfl⟩ q' hq'
    obtain ⟨q, hq, rfl⟩ := mem_shrink.1 hq'
    have := hx q hq
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    nlinarith

theorem shrink_sub_erode {L : RRep} {c : P} {r s δ : ℝ} (hm : Margin L c r) (hs0 : 0 ≤ s)
    (hδ : δ ≤ s * r) : HSet (L.shrink c s) ⊆ HSet (L.erode δ) := by
  intro x hx q' hq'
  obtain ⟨q, hq, rfl⟩ := mem_erode.1 hq'
  have h1 := hx _ (mem_shrink.2 ⟨q, hq, rfl⟩)
  have h2 := hm q hq
  have h3 : δ * wt q.1 ≤ s * r * wt q.1 := mul_le_mul_of_nonneg_right hδ (wt_nonneg _)
  have h4 : s * (q.1 ⬝ᵥ c) ≤ s * (q.2 - r * wt q.1) := mul_le_mul_of_nonneg_left (by linarith) hs0
  simp only at h1 ⊢
  nlinarith

theorem shrink_sub {L L' : RRep} {c : P} {r s δ : ℝ} (hm : Margin L c r) (hs0 : 0 ≤ s)
    (hδ : δ ≤ s * r) (hc : Close L L' δ) : HSet (L.shrink c s) ⊆ HSet L' :=
  (shrink_sub_erode hm hs0 hδ).trans hc

/-- A row of the output that is a row of the template moved by at most `δ` inwards (or outwards by
any amount) holds on the erosion. -/
theorem holds_of_row {L : RRep} {δ : ℝ} {q' : P × ℝ} (q : P × ℝ) (hq : q ∈ L) (hn : q'.1 = q.1)
    (hc : q.2 - δ * wt q.1 ≤ q'.2) {x : P} (hx : x ∈ HSet (L.erode δ)) : q'.1 ⬝ᵥ x ≤ q'.2 := by
  have := hx _ (mem_erode.2 ⟨q, hq, rfl⟩)
  rw [hn]; simp only at this; linarith

/-- A row of the output whose half-plane contains the template holds on the erosion. -/
theorem holds_of_contains {L : RRep} {δ : ℝ} {q' : P × ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ y ∈ HSet L, q'.1 ⬝ᵥ y ≤ q'.2) {x : P} (hx : x ∈ HSet (L.erode δ)) :
    q'.1 ⬝ᵥ x ≤ q'.2 := by
  apply hc
  intro q hq
  have h1 := hx _ (mem_erode.2 ⟨q, hq, rfl⟩)
  have := mul_nonneg hδ (wt_nonneg q.1)
  simp only at h1; linarith

/-- The row criterion for `Close`. -/
theorem close_of_rows {L L' : RRep} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ q' ∈ L', (∃ q ∈ L, q'.1 = q.1 ∧ q.2 - δ * wt q.1 ≤ q'.2) ∨
      ∀ y ∈ HSet L, q'.1 ⬝ᵥ y ≤ q'.2) : Close L L' δ := by
  intro x hx q' hq'
  rcases h q' hq' with ⟨q, hq, hn, hc⟩ | hc
  · exact holds_of_row q hq hn hc hx
  · exact holds_of_contains hδ hc hx

/-- Shifting commutes with shrinking (about the shifted center). -/
theorem shift_shrink (L : RRep) (c t : P) (s : ℝ) :
    (L.shrink c s).shift t = (L.shift t).shrink (c + t) s := by
  simp only [RRep.shrink, RRep.shift, List.map_map]
  congr 1
  funext q
  simp only [Function.comp, dotProduct_add, Prod.mk.injEq, true_and]
  ring

/-- Shrunken and translated templates lie in the translated output pieces. -/
theorem shrink_shift_sub {L L' : RRep} {c : P} {r s δ : ℝ} (hm : Margin L c r) (hs0 : 0 ≤ s)
    (hδ : δ ≤ s * r) (hc : Close L L' δ) (t : P) :
    HSet ((L.shrink c s).shift t) ⊆ HSet (L'.shift t) := by
  rw [hSet_shift, hSet_shift]
  intro x hx
  exact shrink_sub hm hs0 hδ hc hx

/-- Shrinking keeps the normals. -/
theorem normals_shrink {L : RRep} {c : P} {s : ℝ} {q' : P × ℝ} (h : q' ∈ L.shrink c s) :
    ∃ q ∈ L, q'.1 = q.1 := by
  obtain ⟨q, hq, rfl⟩ := mem_shrink.1 h
  exact ⟨q, hq, rfl⟩

theorem normals_shift {L : RRep} {t : P} {q' : P × ℝ} (h : q' ∈ L.shift t) :
    ∃ q ∈ L, q'.1 = q.1 := by
  obtain ⟨q, hq, rfl⟩ := mem_shift_iff.1 h
  exact ⟨q, hq, rfl⟩

end

end Hull.Per
