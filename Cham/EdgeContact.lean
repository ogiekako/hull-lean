import Cham.LockApp

/-!
# Contacts along a shared edge

Two convex pieces sharing the segment `p₁p₂` (the first on its left, the second on its right),
each with a point on its own side, cannot be pushed into each other by small translations with
disjoint interiors.
-/

namespace Hull.Cham

open Matrix Set

theorem segRow_swap (a b : P) :
    segRow b a = (-(segRow a b).1, -(segRow a b).2) := by
  simp only [segRow, dot_two, cons_val_zero, cons_val_one, Prod.mk.injEq]
  constructor
  · funext c; fin_cases c <;> simp
  · ring

/-- A direction dual to a nonzero normal, with the size bound used by the contacts. -/
theorem dual_vec {n : P} (hn : n ≠ 0) :
    ∃ v : P, n ⬝ᵥ v = 1 ∧ (|n 0| + |n 1|) * ‖v‖ ≤ 2 := by
  have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := by
    by_contra h
    push Not at h
    have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    exact hn (by funext c; fin_cases c <;> simp [h0, h1])
  set q := n 0 ^ 2 + n 1 ^ 2
  refine ⟨(1 / q) • n, ?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul, dot_two]; field_simp; ring
  · have hv : ‖(1 / q) • n‖ ≤ (|n 0| + |n 1|) / q := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hpos.le
      fin_cases c
      · simp only [Fin.zero_eta]; linarith [abs_nonneg (n 1)]
      · simp only [Fin.mk_one]; linarith [abs_nonneg (n 0)]
    calc (|n 0| + |n 1|) * ‖(1 / q) • n‖ ≤ (|n 0| + |n 1|) * ((|n 0| + |n 1|) / q) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (|n 0| + |n 1|) ^ 2 / q := by ring
      _ ≤ 2 := by
          rw [div_le_iff₀ hpos]
          have : (|n 0| + |n 1|) ^ 2 ≤ 2 * (|n 0| ^ 2 + |n 1| ^ 2) := by
            nlinarith [sq_nonneg (|n 0| - |n 1|)]
          simp only [sq_abs] at this
          linarith

/-- The smallness condition of `contact` from small translations. -/
theorem small_of_bound {n v ta tb : P} {δ : ℝ} (hv : (|n 0| + |n 1|) * ‖v‖ ≤ 2)
    (ha : ∀ c, |ta c| ≤ δ) (hb : ∀ c, |tb c| ≤ δ) :
    ‖ta - tb‖ + (|n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ ≤ 6 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (ha 0)
  have h1 : ‖ta - tb‖ ≤ 2 * δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [ha c, hb c])
  have hna : |n ⬝ᵥ ta| ≤ (|n 0| + |n 1|) * δ := by
    rw [dot_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [ha 0, ha 1, abs_nonneg (n 0), abs_nonneg (n 1)]
  have hnb : |n ⬝ᵥ tb| ≤ (|n 0| + |n 1|) * δ := by
    rw [dot_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [hb 0, hb 1, abs_nonneg (n 0), abs_nonneg (n 1)]
  have : (|n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ ≤ 4 * δ := by
    calc (|n ⬝ᵥ ta| + |n ⬝ᵥ tb|) * ‖v‖ ≤ (2 * (|n 0| + |n 1|) * δ) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = 2 * δ * ((|n 0| + |n 1|) * ‖v‖) := by ring
      _ ≤ 2 * δ * 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 4 * δ := by ring
  linarith

/-- **Contact along a shared edge.** -/
theorem edge_contact {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B) {p1 p2 a3 b3 ta tb : P}
    {r M δ : ℝ} (h1A : p1 ∈ A) (h2A : p2 ∈ A) (h3A : a3 ∈ A) (h1B : p1 ∈ B) (h2B : p2 ∈ B)
    (h3B : b3 ∈ B)
    (hMa : ∀ c, |a3 c - p1 c| ≤ M ∧ |a3 c - p2 c| ≤ M)
    (hMb : ∀ c, |b3 c - p1 c| ≤ M ∧ |b3 c - p2 c| ≤ M) (hM : 0 < M)
    (hDa : 4 * r * M ≤ det2 (p2 - p1) (a3 - p1)) (hDb : 4 * r * M ≤ det2 (p1 - p2) (b3 - p2))
    (hr : 0 < r) (ha : ∀ c, |ta c| ≤ δ) (hb : ∀ c, |tb c| ≤ δ) (hδ : 6 * δ < r)
    (hd : Disjoint (interior (Shift A ta)) (interior (Shift B tb))) :
    (segRow p1 p2).1 ⬝ᵥ ta ≤ (segRow p1 p2).1 ⬝ᵥ tb := by
  set n := (segRow p1 p2).1 with hn
  set c := (segRow p1 p2).2 with hc
  have h4 : 0 < 4 * r * M := by positivity
  have hDa0 : 0 < det2 (p2 - p1) (a3 - p1) := h4.trans_le hDa
  have hDb0 : 0 < det2 (p1 - p2) (b3 - p2) := h4.trans_le hDb
  have hn0 : n ≠ 0 := by
    intro h0
    have e0 : p2 1 - p1 1 = 0 := by have := congrFun h0 0; simpa [hn, segRow] using this
    have e1 : p2 0 - p1 0 = 0 := by
      have := congrFun h0 1; simp [hn, segRow] at this; linarith
    have : det2 (p2 - p1) (a3 - p1) = 0 := by
      simp only [det2, Pi.sub_apply]; rw [e0, e1]; ring
    linarith
  obtain ⟨v, hv1, hv2⟩ := dual_vec hn0
  set p : P := (1 / 2 : ℝ) • (p1 + p2) with hp
  have hnp : n ⬝ᵥ p = c := by
    simp only [hn, hc, hp, segRow, dot_two, cons_val_zero, cons_val_one, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  have hsw := segRow_swap p1 p2
  have key := tri_contact (a1 := p1) (a2 := p2) (a3 := a3) (b1 := p2) (b2 := p1) (b3 := b3)
    (p := p) (n := n) (v := v) (ta := ta) (tb := tb) (c := c) (c' := c) (r := r) hA hB
    h1A h2A h3A h2B h1B h3B hDa0 hDb0 ⟨1, one_pos, by rw [one_smul], by rw [one_mul]⟩
    ⟨1, one_pos, by rw [hsw, one_smul], by rw [hsw, one_mul]⟩ ?_ ?_ ?_ ?_ hv1 hnp ?_ hd
  · linarith
  all_goals try simp only [hp, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  · obtain ⟨-, m0⟩ := hMa 0; obtain ⟨-, m1⟩ := hMa 1
    have : det2 (p2 - p1) (a3 - p1) = (a3 0 - p2 0) * (p1 1 - p2 1) - (a3 1 - p2 1) * (p1 0 - p2 0) := by
      simp only [det2, Pi.sub_apply]; ring
    nlinarith [abs_nonneg (a3 1 - p2 1), abs_nonneg (a3 0 - p2 0)]
  · obtain ⟨m0, -⟩ := hMa 0; obtain ⟨m1, -⟩ := hMa 1
    rw [abs_sub_comm (p1 1), abs_sub_comm (p1 0)]
    have : det2 (p2 - p1) (a3 - p1) = (p1 0 - a3 0) * (p2 1 - a3 1) - (p1 1 - a3 1) * (p2 0 - a3 0) := by
      simp only [det2, Pi.sub_apply]; ring
    nlinarith [abs_nonneg (a3 1 - p1 1), abs_nonneg (a3 0 - p1 0)]
  · obtain ⟨m0, -⟩ := hMb 0; obtain ⟨m1, -⟩ := hMb 1
    have : det2 (p1 - p2) (b3 - p2) = (b3 0 - p1 0) * (p2 1 - p1 1) - (b3 1 - p1 1) * (p2 0 - p1 0) := by
      simp only [det2, Pi.sub_apply]; ring
    nlinarith [abs_nonneg (b3 1 - p1 1), abs_nonneg (b3 0 - p1 0)]
  · obtain ⟨-, m0⟩ := hMb 0; obtain ⟨-, m1⟩ := hMb 1
    rw [abs_sub_comm (p2 1), abs_sub_comm (p2 0)]
    have : det2 (p1 - p2) (b3 - p2) = (p2 0 - b3 0) * (p1 1 - b3 1) - (p2 1 - b3 1) * (p1 0 - b3 0) := by
      simp only [det2, Pi.sub_apply]; ring
    nlinarith [abs_nonneg (b3 1 - p2 1), abs_nonneg (b3 0 - p2 0)]
  · have := small_of_bound hv2 ha hb
    rw [sub_self, abs_zero, zero_add]
    linarith

end Hull.Cham
