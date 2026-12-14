import Per.CSig
import Per.CutVal

/-!
# The path values at a solution (completeness)

The ideal path values `Vp` (Per/PIneqs.lean) are bounded above by a *column potential*: if every
column has at most one designated junction, the value of column `s` is at most
`gpot s = max (fl s) (gpot (s - 1) + step s)` (or `fl s` without a junction), where `step s` is
the step of the junction of column `s` (`Vp_le_gpot`). Together with the lower bounds of
`PathVal.climb` this gives the exact values along the paths of the layout of a core instance.

* `colUniq`: in the layout of a geometric system every column has at most one designated
  junction (`GSys.stepInfo_row`).
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand PIneqs

noncomputable section

namespace CPath

variable {L : PLay} {nS : ℕ} {U fl : ℕ → ℝ}

/-- The step of a junction. -/
def stp (L : PLay) (nS : ℕ) (U : ℕ → ℝ) (r s : ℕ) : ℝ :=
  (L.lam (r + 1) s : ℝ) * (xs nS U r - xs nS U (r + 1))

/-- The sum of the steps of the designated junctions of column `s` (below row `L.N`). -/
def colStep (L : PLay) (nS : ℕ) (U : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.range L.N, if L.des (r + 1) s then stp L nS U r s else 0

/-- Column `s` has a designated junction (below row `L.N`). -/
def HasStep (L : PLay) (s : ℕ) : Prop := ∃ r < L.N, L.des (r + 1) s = true

/-- The test of `HasStep`. -/
def hasStep (L : PLay) (s : ℕ) : Bool := (List.range L.N).any fun r => L.des (r + 1) s

theorem hasStep_iff {L : PLay} {s : ℕ} : hasStep L s = true ↔ HasStep L s := by
  simp [hasStep, HasStep]

/-- **The column potential.** -/
def gpot (L : PLay) (nS : ℕ) (U fl : ℕ → ℝ) : ℕ → ℝ
  | 0 => fl 0
  | s + 1 =>
      if hasStep L (s + 1) then max (fl (s + 1)) (gpot L nS U fl s + colStep L nS U (s + 1))
      else fl (s + 1)

/-- At most one designated junction per column. -/
def ColUniq (L : PLay) : Prop := ∀ r r' s, L.des r s = true → L.des r' s = true → r = r'

theorem fl_le_gpot (s : ℕ) : fl s ≤ gpot L nS U fl s := by
  cases s with
  | zero => exact le_rfl
  | succ s =>
    simp only [gpot]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem colStep_eq (hu : ColUniq L) {r s : ℕ} (hr : r < L.N) (hd : L.des (r + 1) s = true) :
    colStep L nS U s = stp L nS U r s := by
  unfold colStep
  rw [Finset.sum_eq_single r]
  · rw [if_pos hd]
  · intro r' _ hne
    rw [if_neg]
    intro hd'
    exact hne (by have := hu _ _ _ hd' hd; omega)
  · intro h; exact absurd (Finset.mem_range.2 hr) h

theorem gpot_step (hu : ColUniq L) {r s : ℕ} (hs : 1 ≤ s) (hr : r < L.N)
    (hd : L.des (r + 1) s = true) :
    gpot L nS U fl (s - 1) + stp L nS U r s ≤ gpot L nS U fl s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, gpot]
  rw [if_pos (hasStep_iff.2 ⟨r, hr, hd⟩), colStep_eq hu hr hd]
  exact le_max_right _ _

/-- **The potential bounds the path values.** -/
theorem Vp_le_gpot (hu : ColUniq L) (hP : PathOK L Ml) :
    ∀ r s, Vp L nS U fl r s ≤ gpot L nS U fl s
  | 0, s => fl_le_gpot s
  | r + 1, s => by
    simp only [Vp]
    split_ifs with hd
    · refine max_le (Vp_le_gpot hu hP r s) ?_
      obtain ⟨-, hrN, hs1, -⟩ := hP.des _ _ hd
      have := gpot_step (nS := nS) (U := U) (fl := fl) hu hs1 (by omega) hd
      have ih := Vp_le_gpot hu hP r (s - 1)
      unfold stp at this
      linarith
    · exact Vp_le_gpot hu hP r s

/-- A column without designated junctions keeps its floor. -/
theorem gpot_none {s : ℕ} (h : ¬ HasStep L s) : gpot L nS U fl s = fl s := by
  cases s with
  | zero => rfl
  | succ s => simp only [gpot]; rw [if_neg (fun h' => h (hasStep_iff.1 h'))]

/-- A column with its junction at row `r + 1`. -/
theorem gpot_some (hu : ColUniq L) {r s : ℕ} (hs : 1 ≤ s) (hr : r < L.N)
    (hd : L.des (r + 1) s = true) :
    gpot L nS U fl s = max (fl s) (gpot L nS U fl (s - 1) + stp L nS U r s) := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, gpot]
  rw [if_pos (hasStep_iff.2 ⟨r, hr, hd⟩), colStep_eq hu hr hd]

end CPath

namespace GSys

variable (G : GSys)

/-- The row of a designated junction is determined by its column. -/
theorem stepInfo_row {r r' s a a' : ℕ} {x x' : TCode} (h : G.stepInfo r s = some (a, x))
    (h' : G.stepInfo r' s = some (a', x')) : r = r' := by
  obtain ⟨-, hc | ht⟩ := G.stepInfo_some h <;> obtain ⟨-, hc' | ht'⟩ := G.stepInfo_some h'
  · obtain ⟨-, C, hC, hi⟩ := hc
    obtain ⟨-, C', hC', hi'⟩ := hc'
    rw [hC] at hC'
    cases Option.some.inj hC'
    rcases cutInfo_some hi with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;>
    rcases cutInfo_some hi' with ⟨f1, f2, -⟩ | ⟨f1, f2, -⟩ | ⟨f1, f2, -⟩ | ⟨f1, f2, -⟩ <;>
    omega
  · omega
  · omega
  · obtain ⟨-, T, hT, hi⟩ := ht
    obtain ⟨-, T', hT', hi'⟩ := ht'
    rw [hT] at hT'
    cases Option.some.inj hT'
    obtain ⟨l, t, hl, -, -, hs, hr, -⟩ := testInfo_some hi
    obtain ⟨l', t', hl', -, -, hs', hr', -⟩ := testInfo_some hi'
    have : l = l' := by omega
    subst this
    rw [hl] at hl'
    cases Option.some.inj hl'
    rw [hr, hr']

/-- **At most one designated junction per column.** -/
theorem colUniq (P : LPar) : CPath.ColUniq (G.play P) := by
  intro r r' s hd hd'
  simp only [play, stepAt, Option.isSome_map] at hd hd'
  obtain ⟨⟨a, x⟩, hs⟩ := Option.isSome_iff_exists.1 hd
  obtain ⟨⟨a', x'⟩, hs'⟩ := Option.isSome_iff_exists.1 hd'
  exact G.stepInfo_row hs hs'

end GSys

end

end Hull.Per
