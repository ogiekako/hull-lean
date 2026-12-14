import Cham.PlaneBridge

/-!
# The lock for the concrete construction

If the output pieces are translated with disjoint interiors, the base fixed, and the hull has area
at most the area of the zero tiling plus `ρ`, every translation is below `1/E`.
-/

namespace Hull.Cham

open Set Metric MeasureTheory

theorem thick_mono {K : Set P} {a b : ℝ} (h : a ≤ b) : Thick K a ⊆ Thick K b :=
  fun _ ⟨k, hk, hx⟩ => ⟨k, hk, hx.trans h⟩

namespace Lay

open Sig

variable {S : Sys} {n : ℕ}

/-- The number of pieces. -/
noncomputable abbrev NP (S : Sys) (n : ℕ) : ℕ := Fintype.card (Pc (tmpl S n))

theorem M₀_ge (hW : WF S n) : 1 ≤ M₀ S n := by
  unfold M₀ Dq
  have h1 := D₁_pos hW
  have h2 : 1 ≤ R₁ S n := by unfold R₁; omega
  have h3 : 1 ≤ D₁ S n ^ 2 := Nat.one_le_pow _ _ h1
  nlinarith

/-- **The lock for the output.** -/
theorem lock_out (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) (E : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρr : ρ ≤ (rq S : ℝ))
    (hρq : 4 * ρ < q₀ (NP S n) E (M₀ S n))
    (hρC : 4 * Dl (Kz hW) (rq S) (R₁ S n) ^ 2 * C0 (NP S n) (rq S) (R₁ S n) * ρ <
      q₀ (NP S n) E (M₀ S n) ^ 2 * (rq S : ℝ) ^ 2)
    (hτρ : ((τ * Cδ S : ℚ) : ℝ) ≤ ρ) (t : Pc (tmpl S n) → P)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (interior (Shift (outV hW hs hτ k).set (t k)))
        (interior (Shift (outV hW hs hτ k').set (t k'))))
    (hb : t .base = 0)
    (harea : volume (convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t k))) ≤
      ENNReal.ofReal (Aof (Kz hW) + ρ)) :
    ∀ k c, (E : ℝ) * |t k c| < 1 := by
  have hr : (0 : ℝ) < rq S := by exact_mod_cast rq_pos
  have key := lock (Kz hW) ((eP S n).symm .base) E (M₀ S n) (nBound_Kz hW) (M₀_ge hW)
    (unique_Kz hW) (fun i => xcen (eP S n i)) (rq S) (R₁ S n) hr
    (fun i => by rw [kset_Kz]; have := ball_tmpl hW (eP S n i); push_cast at this ⊢; exact this)
    (fun i => by rw [kset_Kz]; exact tmpl_sub_ball hW _)
    ρ hρ0 hρr hρq hρC (fun i => (outV hW hs hτ (eP S n i)).set)
    (fun i => (outV hW hs hτ _).convex) (fun i => (outV hW hs hτ _).isCompact)
    (fun i => by
      rw [kset_Kz]; exact (piece_thick hW hs hτ _).1.trans (thick_mono hτρ))
    (fun i => by
      rw [kset_Kz]; exact (piece_thick hW hs hτ _).2.trans (thick_mono hτρ))
    (fun i => t (eP S n i))
    (fun i j hij => hdisj _ _ (fun h => hij ((eP S n).injective h)))
    (by simp [hb])
    (by
      have e : (⋃ i, Shift (outV hW hs hτ (eP S n i)).set (t (eP S n i))) =
          ⋃ k, Shift (outV hW hs hτ k).set (t k) :=
        (eP S n).surjective.iUnion_comp (fun k => Shift (outV hW hs hτ k).set (t k))
      rw [e]; exact harea)
  intro k c
  have := key ((eP S n).symm k) c
  simpa using this

end Lay

end Hull.Cham
