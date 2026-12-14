import Mathlib

/-!
# The accounting lemma of the reduction template (`lem:template`)

Both hardness reductions (area and perimeter) end with the same step: a placement within the
budget is read as data for a *core*, and an inequality from the outline bound turns that data
into a solution of the core. This file proves that step abstractly.

A core has bits `b : β`, points `z : V` in a seminormed group (the paper uses `ℝⁿ` with the
sup norm), a
violation `R b z ≥ 0` of the linear tests (in the paper, the largest violation of finitely many
affine tests, cut at `0`), a sum of local terms `G z`, and a threshold `G0`. A solution is a pair
with `R b z = 0` and `G z ≤ G0`.

A placement `X` determines bits `bit X`, a point `pt X`, a penalty `pen X ≥ 0` and a read local
value `gh X`. Both cases use one inequality from the outline bound,

  `Φ ≥ L + κ · pen + lam · (gh - G0)`,

and differ in the sign of the local part `gh - G0`.

* (A) sign-definite: `gh ≥ G0` for every placement, and `pen = 0`, `gh = G0` give a solution.
  A placement within the budget then has `pen = 0` and `gh = G0`; nothing quantitative is used.
* (B) sign-indefinite: `pen = err + R`, `|gh - G| ≤ K₁ (err + R)`, `G` is `K₂`-Lipschitz with
  `|G 0| ≤ K₂`, `‖z‖ ≤ 1 + R b z`, and for every `b` either `R b ≥ 1/M` everywhere or every
  point is within `M R b z` of a feasible point; with `κ ≥ 2 lam K₁` and
  `κ > 4 lam M (2 K₂ + |G0|)`.

`sound_A` and `sound_B` state soundness (a placement within the budget gives a solution);
`template_A` and `template_B` add a completeness hypothesis and state the equivalence.
-/

namespace Hull.Core.Template

variable {β V : Type*}

/-- A core (named `TCore` to avoid `Hull.Core.Template.Core`): violation of the tests, sum of local terms, threshold. -/
structure TCore (β V : Type*) where
  R : β → V → ℝ
  G : V → ℝ
  G0 : ℝ
  R_nonneg : ∀ b z, 0 ≤ R b z

/-- A solution of the core. -/
def TCore.Sol (c : TCore β V) (b : β) (z : V) : Prop := c.R b z = 0 ∧ c.G z ≤ c.G0

/-! ## Case (A) -/

/-- Case (A) for one placement: the local part `gh - G0` is nonnegative, so a placement within
the budget has `pen = 0` and `gh = G0`. -/
theorem caseA_point (c : TCore β V) {b : β} {z : V} {Φ L pen κ lam gh : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hpen : 0 ≤ pen) (hsign : c.G0 ≤ gh)
    (hbud : Φ ≤ L) (hlow : L + κ * pen + lam * (gh - c.G0) ≤ Φ)
    (hread : pen = 0 → gh = c.G0 → c.Sol b z) : c.Sol b z := by
  have h1 : 0 ≤ κ * pen := mul_nonneg hκ.le hpen
  have h2 : 0 ≤ lam * (gh - c.G0) := mul_nonneg hlam.le (by linarith)
  have hp : κ * pen = 0 := by linarith
  have hg : lam * (gh - c.G0) = 0 := by linarith
  refine hread ?_ ?_
  · rcases mul_eq_zero.1 hp with h | h
    · exact absurd h hκ.ne'
    · exact h
  · rcases mul_eq_zero.1 hg with h | h
    · exact absurd h hlam.ne'
    · linarith

/-! ## Case (B) -/

/-- Case (B) for one placement. -/
theorem caseB_point [SeminormedAddCommGroup V] (c : TCore β V) {b : β} {z : V} {Φ L E κ lam K₁ K₂ M gh : ℝ}
    (hlam : 0 < lam) (hM : 1 ≤ M) (hE : 0 ≤ E)
    (hbud : Φ ≤ L) (hlow : L + κ * (E + c.R b z) + lam * (gh - c.G0) ≤ Φ)
    (hread : |gh - c.G z| ≤ K₁ * (E + c.R b z))
    (hG0' : |c.G 0| ≤ K₂) (hLip : ∀ w w' : V, |c.G w - c.G w'| ≤ K₂ * ‖w - w'‖)
    (hbox : ∀ w, ‖w‖ ≤ 1 + c.R b w)
    (hdich : (∀ w, 1 / M ≤ c.R b w) ∨
      (∀ w, ∃ w', c.R b w' = 0 ∧ ‖w - w'‖ ≤ M * c.R b w))
    (hK1 : 2 * lam * K₁ ≤ κ) (hK2 : 4 * lam * M * (2 * K₂ + |c.G0|) < κ) :
    ∃ w, c.Sol b w := by
  set R := c.R b z with hRdef
  have hR : 0 ≤ R := c.R_nonneg b z
  have hS : 0 ≤ E + R := by linarith
  have hK2n : 0 ≤ K₂ := le_trans (abs_nonneg _) hG0'
  have hMpos : 0 < M := by linarith
  -- `lam K₂ M ≤ κ / 8` and `lam K₂ ≤ κ / 8`.
  have hlK2M : 8 * (lam * K₂ * M) ≤ κ := by
    have : 0 ≤ lam * M * |c.G0| := by positivity
    nlinarith
  have hlK2 : 8 * (lam * K₂) ≤ κ := by
    have : lam * K₂ ≤ lam * K₂ * M := by
      have := mul_nonneg hlam.le hK2n
      nlinarith
    linarith
  -- `lam K₁ (E + R) ≤ κ (E + R) / 2`.
  have hK1S : lam * (K₁ * (E + R)) ≤ κ / 2 * (E + R) := by
    have := mul_le_mul_of_nonneg_right hK1 hS
    nlinarith
  have hκ : 0 ≤ κ := by
    have : 0 ≤ 4 * lam * M * (2 * K₂ + |c.G0|) := by positivity
    linarith
  have hκE : 0 ≤ κ * E := mul_nonneg hκ hE
  have hκR : 0 ≤ κ * R := mul_nonneg hκ hR
  have hκS : κ * (E + R) = κ * E + κ * R := by ring
  -- The budget: `lam (gh - G0) ≤ - κ (E + R)`.
  have hup : lam * (gh - c.G0) ≤ -(κ * (E + R)) := by linarith
  rcases hdich with hinf | hfeas
  · exfalso
    have hRM : 1 / M ≤ R := hinf z
    -- `|G z| ≤ K₂ (2 + R)`.
    have hGz : |c.G z| ≤ K₂ * (2 + R) := by
      have h1 := hLip z 0
      rw [sub_zero] at h1
      have h2 : K₂ * ‖z‖ ≤ K₂ * (1 + R) := mul_le_mul_of_nonneg_left (hbox z) hK2n
      calc |c.G z| = |(c.G z - c.G 0) + c.G 0| := by ring_nf
        _ ≤ |c.G z - c.G 0| + |c.G 0| := abs_add_le _ _
        _ ≤ K₂ * (2 + R) := by linarith
    have hgh : -(K₂ * (2 + R)) - K₁ * (E + R) ≤ gh := by
      have := (abs_le.mp hread).1
      have := (abs_le.mp hGz).1
      linarith
    have hG0abs := le_abs_self c.G0
    -- `lam (gh - G0) ≥ - lam K₂ (2 + R) - lam K₁ (E + R) - lam |G0|`.
    have hlow2 : lam * (-(K₂ * (2 + R)) - K₁ * (E + R) - |c.G0|) ≤ lam * (gh - c.G0) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam.le
    -- Hence `3 κ R / 8 ≤ lam (2 K₂ + |G0|)`.
    have hkey : 3 * κ / 8 * R ≤ lam * (2 * K₂ + |c.G0|) := by
      have hlR : lam * K₂ * R ≤ κ / 8 * R := by
        have := mul_le_mul_of_nonneg_right hlK2 hR
        nlinarith
      have hexp : lam * (-(K₂ * (2 + R)) - K₁ * (E + R) - |c.G0|) =
          -(2 * (lam * K₂)) - lam * K₂ * R - lam * (K₁ * (E + R)) - lam * |c.G0| := by ring
      have hexp2 : lam * (2 * K₂ + |c.G0|) = 2 * (lam * K₂) + lam * |c.G0| := by ring
      have hexp3 : κ / 2 * (E + R) = κ / 2 * E + κ / 2 * R := by ring
      nlinarith
    -- But `lam (2 K₂ + |G0|) < κ / (4 M) ≤ κ R / 4`.
    have hRpos : 1 ≤ M * R := by
      have := mul_le_mul_of_nonneg_left hRM hMpos.le
      rwa [mul_one_div_cancel hMpos.ne'] at this
    have hκMR : κ ≤ κ * (M * R) := by nlinarith
    have hkM := mul_le_mul_of_nonneg_right hkey hMpos.le
    have hA : 0 ≤ lam * (2 * K₂ + |c.G0|) * M := by positivity
    have e1 : 3 * κ / 8 * R * M = 3 / 8 * (κ * (M * R)) := by ring
    have e2 : 4 * lam * M * (2 * K₂ + |c.G0|) = 4 * (lam * (2 * K₂ + |c.G0|) * M) := by ring
    linarith
  · obtain ⟨w, hw0, hwd⟩ := hfeas z
    refine ⟨w, hw0, ?_⟩
    -- `G w ≤ gh + K₁ (E + R) + K₂ M R`.
    have hGw : c.G w ≤ gh + K₁ * (E + R) + K₂ * (M * R) := by
      have h1 := (abs_le.mp (hLip w z)).2
      have h2 : K₂ * ‖w - z‖ ≤ K₂ * (M * R) := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hwd hK2n
      have := (abs_le.mp hread).1
      linarith
    have hfin : lam * (c.G w - c.G0) ≤ 0 := by
      have h3 : lam * (c.G w - c.G0) ≤
          lam * (gh - c.G0) + lam * (K₁ * (E + R)) + lam * K₂ * M * R := by
        have := mul_le_mul_of_nonneg_left (show c.G w - c.G0 ≤
          (gh - c.G0) + K₁ * (E + R) + K₂ * (M * R) by linarith) hlam.le
        nlinarith
      have h4 : lam * K₂ * M * R ≤ κ / 8 * R := by
        have := mul_le_mul_of_nonneg_right hlK2M hR
        nlinarith
      have hexp3 : κ / 2 * (E + R) = κ / 2 * E + κ / 2 * R := by ring
      linarith
    have : c.G w - c.G0 ≤ 0 := by
      by_contra h
      push Not at h
      have := mul_pos hlam h
      linarith
    linarith

/-! ## The lemma: soundness and the equivalence -/

variable {X : Type*}

/-- Soundness in case (A): every placement within the budget gives a solution. -/
theorem sound_A (c : TCore β V) (Φ : X → ℝ) (L κ lam : ℝ) (bit : X → β) (pt : X → V)
    (pen gh : X → ℝ) (hκ : 0 < κ) (hlam : 0 < lam)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ pen x ∧ c.G0 ≤ gh x ∧
      L + κ * pen x + lam * (gh x - c.G0) ≤ Φ x ∧
      (pen x = 0 → gh x = c.G0 → c.Sol (bit x) (pt x)))
    (x : X) (hx : Φ x ≤ L) : c.Sol (bit x) (pt x) := by
  obtain ⟨hp, hs, hlow, hr⟩ := hread x hx
  exact caseA_point c hκ hlam hp hs hx hlow hr

/-- Soundness in case (B): every placement within the budget gives a solution (at another
point with the same bits). -/
theorem sound_B [SeminormedAddCommGroup V] (c : TCore β V) (Φ : X → ℝ) (L κ lam K₁ K₂ M : ℝ)
    (bit : X → β) (pt : X → V) (err gh : X → ℝ) (hlam : 0 < lam) (hM : 1 ≤ M)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ err x ∧
      L + κ * (err x + c.R (bit x) (pt x)) + lam * (gh x - c.G0) ≤ Φ x ∧
      |gh x - c.G (pt x)| ≤ K₁ * (err x + c.R (bit x) (pt x)))
    (hG0' : |c.G 0| ≤ K₂) (hLip : ∀ w w' : V, |c.G w - c.G w'| ≤ K₂ * ‖w - w'‖)
    (hbox : ∀ b w, ‖w‖ ≤ 1 + c.R b w)
    (hdich : ∀ b, (∀ w, 1 / M ≤ c.R b w) ∨
      (∀ w, ∃ w', c.R b w' = 0 ∧ ‖w - w'‖ ≤ M * c.R b w))
    (hK1 : 2 * lam * K₁ ≤ κ) (hK2 : 4 * lam * M * (2 * K₂ + |c.G0|) < κ)
    (x : X) (hx : Φ x ≤ L) : ∃ w, c.Sol (bit x) w := by
  obtain ⟨hE, hlow, hr⟩ := hread x hx
  exact caseB_point c hlam hM hE hx hlow hr hG0' hLip (hbox _) (hdich _) hK1 hK2

/-- Case (A) with completeness: the core is solvable iff some placement is within the budget. -/
theorem template_A (c : TCore β V) (Φ : X → ℝ) (L κ lam : ℝ) (bit : X → β) (pt : X → V)
    (pen gh : X → ℝ) (hκ : 0 < κ) (hlam : 0 < lam)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ pen x ∧ c.G0 ≤ gh x ∧
      L + κ * pen x + lam * (gh x - c.G0) ≤ Φ x ∧
      (pen x = 0 → gh x = c.G0 → c.Sol (bit x) (pt x)))
    (complete : ∀ b z, c.Sol b z → ∃ x, Φ x ≤ L) :
    (∃ b z, c.Sol b z) ↔ ∃ x, Φ x ≤ L := by
  constructor
  · rintro ⟨b, z, h⟩; exact complete b z h
  · rintro ⟨x, hx⟩
    exact ⟨_, _, sound_A c Φ L κ lam bit pt pen gh hκ hlam hread x hx⟩

/-- Case (B) with completeness: the same equivalence under the robust hypotheses. -/
theorem template_B [SeminormedAddCommGroup V] (c : TCore β V) (Φ : X → ℝ) (L κ lam K₁ K₂ M : ℝ) (bit : X → β)
    (pt : X → V) (err gh : X → ℝ) (hlam : 0 < lam) (hM : 1 ≤ M)
    (hread : ∀ x, Φ x ≤ L → 0 ≤ err x ∧
      L + κ * (err x + c.R (bit x) (pt x)) + lam * (gh x - c.G0) ≤ Φ x ∧
      |gh x - c.G (pt x)| ≤ K₁ * (err x + c.R (bit x) (pt x)))
    (hG0' : |c.G 0| ≤ K₂) (hLip : ∀ w w' : V, |c.G w - c.G w'| ≤ K₂ * ‖w - w'‖)
    (hbox : ∀ b w, ‖w‖ ≤ 1 + c.R b w)
    (hdich : ∀ b, (∀ w, 1 / M ≤ c.R b w) ∨
      (∀ w, ∃ w', c.R b w' = 0 ∧ ‖w - w'‖ ≤ M * c.R b w))
    (hK1 : 2 * lam * K₁ ≤ κ) (hK2 : 4 * lam * M * (2 * K₂ + |c.G0|) < κ)
    (complete : ∀ b z, c.Sol b z → ∃ x, Φ x ≤ L) :
    (∃ b z, c.Sol b z) ↔ ∃ x, Φ x ≤ L := by
  constructor
  · rintro ⟨b, z, h⟩; exact complete b z h
  · rintro ⟨x, hx⟩
    obtain ⟨w, hw⟩ := sound_B c Φ L κ lam K₁ K₂ M bit pt err gh hlam hM hread hG0' hLip hbox
      hdich hK1 hK2 x hx
    exact ⟨_, _, hw⟩

end Hull.Core.Template

#print axioms Hull.Core.Template.sound_A
#print axioms Hull.Core.Template.sound_B
#print axioms Hull.Core.Template.template_A
#print axioms Hull.Core.Template.template_B
