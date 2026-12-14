import Per.LayOK
import Per.PIneqs

/-!
# The designated junctions of the layout of a core instance are internal

The path lemma `PIneqs.path` needs `PathOK`: every designated junction is internal, is not in the
first column of a block of twelve, and has a slope in `[0, Ml]`. For the layout of
`Sys.sys C k σ αη` this holds with `Ml = 2^12`: the steps of a test lie in the at most four columns
`12 j + 3, …, 12 j + 6` before its center, those of a cut in the columns `12 j + 5, …, 12 j + 8`,
and their rows `3 a + 2, 3 a + 3` belong to signals `a < nSig`.
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

/-- Every test has at most four terms. -/
theorem tests_len (hC : WF C) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    T.terms.length ≤ 4 := by
  rcases tests_get C k h with ⟨-, rfl⟩ | ⟨-, -, R, hR, rfl⟩ | ⟨-, -, rfl⟩
  · unfold bitT; split_ifs <;> simp
  · have := (ordRaw_ok k hC (List.mem_of_getElem? hR)).len
    simpa [ordTest] using this
  · unfold joinT; split_ifs <;> simp

theorem stepRow_mem (a : ℕ) (c : ℚ) : GSys.stepRow a c = 3 * a + 2 ∨ GSys.stepRow a c = 3 * a + 3 := by
  unfold GSys.stepRow; split_ifs <;> simp

/-- The position of a designated junction of the system. -/
theorem SysPar.step_pos (h : SysPar C k σ αη P) {r s a : ℕ} {x : TCode}
    (hs : (sys C k σ αη).stepInfo r s = some (a, x)) :
    (r = 3 * a + 2 ∨ r = 3 * a + 3) ∧ 12 * ((s - 1) / 12) + 3 ≤ s ∧ s ≤ 12 * ((s - 1) / 12) + 8 ∧
      (s - 1) / 12 < P.m := by
  have hblk := h.blocks
  obtain ⟨hs1, hcase⟩ := GSys.stepInfo_some _ hs
  rcases hcase with ⟨hj, C', -, hc⟩ | ⟨hj, T, hT, ht⟩
  · have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
    rcases GSys.cutInfo_some hc with ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3, -⟩ | ⟨e1, e2, e3, -⟩ |
        ⟨e1, e2, e3, -⟩ <;> subst e3 <;> simp only [GSys.ctr] at e1 <;>
      refine ⟨by omega, by omega, by omega, by omega⟩
  · obtain ⟨l, t, -, ht1, -, -, hr, hlo, hhi⟩ := GSys.testInfo_some ht
    have hlen := tests_len (k := k) h.hC hT
    have hi : (s - 1) / 12 - (sys C k σ αη).cuts.length < (tests C k).length :=
      (List.getElem?_eq_some_iff.1 hT).1
    have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
    simp only [GSys.ctr] at hlo hhi
    change (tests C k)[(s - 1) / 12 - (sys C k σ αη).cuts.length]? = some T at hT
    change T.terms.length ≤ 4 at hlen
    subst ht1
    refine ⟨by rcases stepRow_mem t.1 t.2.1 with e | e <;> omega, by omega, by omega, by omega⟩

/-- **The layout of a core instance satisfies the hypotheses of the path lemma.** -/
theorem SysPar.pathOK (h : SysPar C k σ αη P) : PIneqs.PathOK ((sys C k σ αη).play P) (2 ^ 12) := by
  have hL := sys_lamOK (σ := σ) h.hC h.hk h.αη0.le h.hcl
  have hα₁ : 1 / 4 + αη * nSig C k ≤ 1 / 2 := by linarith [h.αη1]
  have hdes : ∀ r s, ((sys C k σ αη).play P).des r s = true →
      ∃ a x, (sys C k σ αη).stepInfo r s = some (a, x) := by
    intro r s hd
    simp only [GSys.play, GSys.stepAt, Option.isSome_map] at hd
    obtain ⟨⟨a, x⟩, hax⟩ := Option.isSome_iff_exists.1 hd
    exact ⟨a, x, hax⟩
  refine ⟨fun r s hd => ?_, fun r s hd => ?_, by norm_num⟩
  · obtain ⟨a, x, hax⟩ := hdes r s hd
    have ha : a < nSig C k := (hL.ok hax).2
    have hrows := h.rows
    obtain ⟨hr, h1, h2, h3⟩ := h.step_pos hax
    change 1 ≤ r ∧ r < P.N ∧ 1 ≤ s ∧ s < P.N ∧ s % 12 ≠ 1
    have hN : P.N = 12 * P.m + 6 := rfl
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨a, x, hax⟩ := hdes r s hd
    rw [GSys.play_lam_some P hax]
    have h1 := hL.lam_le (by norm_num) hax
    have h2 := hL.lam_ge hα₁ hax
    constructor
    · exact_mod_cast (zero_le_one.trans h2)
    · exact_mod_cast h1

end Sys

end Hull.Per
