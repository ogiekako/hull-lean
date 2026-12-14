import Per.Frame

/-!
# Fixing the frame and the hull

Two translates `K`, `K + v` of the frame. If `W` of their vertices is at most `per K + 2 w + η`
(where `W` of the vertices of `K` is at least `per K`, by `cal`), then `‖v‖ ≤ w + η / 2`
(`norm_le_of_W`). If moreover `K` contains an open box of width `w` and height `H > w + η / 2` and
the interiors of `K` and `K + v` are disjoint, the boxes do not meet, so `|v 0| ≥ w`
(`box_meet`). Then `v = (± (w + σ), q)` with `0 ≤ σ ≤ η / 2` and `q² ≤ w η + η² / 4`
(`frame_fix`).

A point whose addition raises `W` by at most `ζ` is within `√(16 D ζ)` of every supporting line
(`near_hull`, from `bump_ge`). This is "From perimeter to small gaps" in `lem:perlock`.
-/

open ConnLean Schoenflies Set MeasureTheory Real
noncomputable section
namespace Hull.Per

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem norm_le_of_W (k : ι → Plane) (v : Plane) {perK w η : ℝ} (hK : perK ≤ W k)
    (hW : W (Sum.elim k (fun i => k i + v)) ≤ perK + 2 * w + η) : ‖v‖ ≤ w + η / 2 := by
  rw [W_pair] at hW
  linarith

/-- Two open boxes of the same size meet unless the shift is at least the width or the height. -/
theorem box_meet {a b c d v0 v1 : ℝ} (h0 : |v0| < b - a) (h1 : |v1| < d - c) :
    ∃ x0 x1 : ℝ, a < x0 ∧ x0 < b ∧ c < x1 ∧ x1 < d ∧ a < x0 - v0 ∧ x0 - v0 < b ∧
      c < x1 - v1 ∧ x1 - v1 < d := by
  have h0' := abs_lt.1 h0
  have h1' := abs_lt.1 h1
  refine ⟨(max a (a + v0) + min b (b + v0)) / 2, (max c (c + v1) + min d (d + v1)) / 2, ?_⟩
  have e1 := le_max_left a (a + v0)
  have e2 := le_max_right a (a + v0)
  have e3 := min_le_left b (b + v0)
  have e4 := min_le_right b (b + v0)
  have e5 := le_max_left c (c + v1)
  have e6 := le_max_right c (c + v1)
  have e7 := min_le_left d (d + v1)
  have e8 := min_le_right d (d + v1)
  have f1 : max a (a + v0) < min b (b + v0) := by
    rcases max_cases a (a + v0) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases b (b + v0) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith
  have f2 : max c (c + v1) < min d (d + v1) := by
    rcases max_cases c (c + v1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rcases min_cases d (d + v1) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- The frame lemma: the second copy is shifted horizontally by at least `w` and at most
`w + η / 2`, and vertically by at most `√(w η + η² / 4)`. -/
theorem frame_fix {v : Plane} {w η H : ℝ} (hw : 0 ≤ w) (hη : 0 ≤ η) (hv : ‖v‖ ≤ w + η / 2)
    (hH : w + η / 2 < H) (hbox : w ≤ |v 0| ∨ H ≤ |v 1|) :
    w ≤ |v 0| ∧ |v 0| ≤ w + η / 2 ∧ v 1 ^ 2 ≤ w * η + η ^ 2 / 4 := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have h0 : |v 0| ≤ ‖v‖ := by
    have : |v 0| ^ 2 ≤ ‖v‖ ^ 2 := by rw [hn, sq_abs]; nlinarith [sq_nonneg (v 1)]
    exact abs_le_of_sq_le_sq' this (norm_nonneg _) |>.2 |> fun h => by
      nlinarith [abs_nonneg (v 0), norm_nonneg v]
  have h1 : |v 1| ≤ ‖v‖ := by
    have : |v 1| ^ 2 ≤ ‖v‖ ^ 2 := by rw [hn, sq_abs]; nlinarith [sq_nonneg (v 0)]
    nlinarith [abs_nonneg (v 1), norm_nonneg v]
  have hx : w ≤ |v 0| := by
    rcases hbox with h | h
    · exact h
    · linarith
  refine ⟨hx, by linarith, ?_⟩
  have : ‖v‖ ^ 2 ≤ (w + η / 2) ^ 2 := by
    have := norm_nonneg v
    nlinarith
  have hx2 : w ^ 2 ≤ v 0 ^ 2 := by rw [← sq_abs (v 0)]; nlinarith
  nlinarith

/-- A point that raises `W` by at most `ζ` stays within `√(16 D ζ)` of each supporting line. -/
theorem near_hull {κ : Type} [Fintype κ] [Nonempty κ] (q : ι → Plane) (q' : κ → Plane)
    (x : Plane) (j₀ : κ) (hx : q' j₀ = x) (hq : ∀ i, ∃ j, q' j = q i) {D ζ : ℝ} (hD : 0 < D)
    (hdiam : ∀ i, |x 0 - q i 0| + |x 1 - q i 1| ≤ D) (hW : W q' ≤ W q + ζ) (φ₀ : ℝ) :
    dotp (nrm φ₀) x ≤ supp q φ₀ + Real.sqrt (16 * D * ζ) := by
  set h := dotp (nrm φ₀) x - supp q φ₀ with hh
  by_cases hpos : 0 < h
  · obtain ⟨i₀, hi₀⟩ := exists_supp q φ₀
    have hhD : h ≤ D := by
      have e : h = dotp (nrm φ₀) (x - q i₀) := by rw [dotp_sub, hh, hi₀]
      rw [e, dotp_nrm]
      have := hdiam i₀
      have s1 := abs_le.1 (abs_sin_le_one φ₀)
      have s2 := abs_le.1 (abs_cos_le_one φ₀)
      simp only [PiLp.sub_apply]
      have a1 := abs_le.1 (le_refl |x 0 - q i₀ 0|)
      have a2 := abs_le.1 (le_refl |x 1 - q i₀ 1|)
      have m1 : -sin φ₀ * (x 0 - q i₀ 0) ≤ |x 0 - q i₀ 0| := by
        have := abs_mul (-sin φ₀) (x 0 - q i₀ 0)
        have := le_abs_self (-sin φ₀ * (x 0 - q i₀ 0))
        have : |-sin φ₀| ≤ 1 := by rw [abs_neg]; exact abs_sin_le_one φ₀
        nlinarith [abs_nonneg (x 0 - q i₀ 0), abs_nonneg (-sin φ₀)]
      have m2 : cos φ₀ * (x 1 - q i₀ 1) ≤ |x 1 - q i₀ 1| := by
        have := abs_mul (cos φ₀) (x 1 - q i₀ 1)
        have := le_abs_self (cos φ₀ * (x 1 - q i₀ 1))
        have := abs_cos_le_one φ₀
        nlinarith [abs_nonneg (x 1 - q i₀ 1), abs_nonneg (cos φ₀)]
      linarith
    have hsep : ∀ i, dotp (nrm φ₀) (q i) + h ≤ dotp (nrm φ₀) x := by
      intro i; have := le_supp q φ₀ i; linarith
    have hb := bump_ge q q' x j₀ hx hq φ₀ h D hpos hD hhD hsep hdiam
    have hsq : h ^ 2 ≤ 16 * D * ζ := by
      have : h ^ 2 / (16 * D) ≤ ζ := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have : h ≤ Real.sqrt (16 * D * ζ) := Real.le_sqrt_of_sq_le hsq
    linarith
  · have := Real.sqrt_nonneg (16 * D * ζ)
    linarith

end Hull.Per
