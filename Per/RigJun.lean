import Per.RigAnc

/-!
# Diagonal neighbours at every junction

At a junction `(r, s)` the lower-left cell `(s - 1, r - 1)` and the upper-right cell `(s, r)` are
cut along a common line of slope `-λ` (rows `TR` and `BL`). The junction slopes are at least `1`,
at most `M`, and pairwise `δ`-separated (`CutOK.lam1`, `lamI`). So every template row is `δ` away
from the direction `(1, -λ)` or parallel to it, and the only parallel row facing the cut side of
the upper-right cell is the cut side of the lower-left cell (`jn_facts`). The strip lemma then glues
the two cells together (`jn_glue`). These are the mates of `Boxy.rigid`.

The cut side of the upper-right cell is whole: its two ends lie in the cell, notches included
(`mem_cell_jn`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix

noncomputable section

/-! ## Gluing along an edge whose rows are known -/

namespace Cfg

variable {π : PT} {C : Cfg π} {r : ℝ}

/-- **Gluing along an edge of direction `(1, σ)`**, given what the edge sees: every row is `δ` away
from the direction or parallel to it, the rows are bounded across it, and only one row of another
piece faces it. -/
theorem glue_mod (hC : C.OK r) {σ δ M' Kσ : ℝ} (hδ0 : 0 < δ) (hM' : 0 ≤ M' + 11)
    (hKσ : 1 + |σ| ≤ Kσ)
    (hfacts : ∀ j, ∀ q ∈ π.L0 j, (q.1 ⬝ᵥ ![1, σ] ≠ 0 → δ ≤ |q.1 ⬝ᵥ ![1, σ]|) ∧
      |q.1 ⬝ᵥ ![σ, -1]| ≤ M' + 11)
    (hfe : ∀ i, ∀ q ∈ π.ext i, δ ≤ |q.1 ⬝ᵥ ![1, σ]| ∧ |q.1 ⬝ᵥ ![σ, -1]| ≤ M' + 11)
    {S U : PPc π} {qS qU : P × ℝ} {Q1 Q2 : P} {w : ℝ}
    (hqS : qS ∈ π.L0 S) (hn : qS.1 = ![σ, -1]) (hQ1 : Q1 ∈ HSet (π.L0 S))
    (hQ2 : Q2 ∈ HSet (π.L0 S)) (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hw : w ≠ 0) (hd : Q2 - Q1 = w • ![1, σ])
    (hUline : ∀ x ∈ HSet (π.L0 U), qU.1 ⬝ᵥ x = qU.2 →
      qS.1 ⬝ᵥ x = qS.2 ∧ (Q2 - Q1) ⬝ᵥ Q1 ≤ (Q2 - Q1) ⬝ᵥ x ∧ (Q2 - Q1) ⬝ᵥ x ≤ (Q2 - Q1) ⬝ᵥ Q2)
    (huniq : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ ![1, σ] = 0 → q.1 ⬝ᵥ ![σ, -1] < 0 →
      j = U ∧ q = qU)
    {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC S A t w δ M' < 1) :
    ∀ i, |(C.t U - C.t S + C.s • (C.c U - C.c S)) i| ≤ Kσ * (C.gC S A t w δ M' * |w| + t) := by
  have hs1 := hC.s1
  have hs0 := hC.s0
  have h1s : 0 < 1 - C.s := by linarith
  have hw0 : 0 < |w| := abs_pos.2 hw
  set Λ := (M' + 11) / (δ * |w|) with hΛ
  have hΛ0 : 0 ≤ Λ := div_nonneg hM' (by positivity)
  have hrow : ∀ a : P, (a ⬝ᵥ ![1, σ] ≠ 0 → δ ≤ |a ⬝ᵥ ![1, σ]|) → |a ⬝ᵥ ![σ, -1]| ≤ M' + 11 →
      a ⬝ᵥ (Q2 - Q1) ≠ 0 → |a ⬝ᵥ qS.1| ≤ Λ * |a ⬝ᵥ (Q2 - Q1)| := by
    intro a h1 h2 h3
    rw [hd, dotProduct_smul, smul_eq_mul] at h3 ⊢
    have h4 : a ⬝ᵥ ![1, σ] ≠ 0 := fun h => h3 (by rw [h, mul_zero])
    have h5 := h1 h4
    rw [hn, abs_mul, hΛ]
    calc |a ⬝ᵥ ![σ, -1]| ≤ M' + 11 := h2
      _ = (M' + 11) / (δ * |w|) * (|w| * δ) := by field_simp
      _ ≤ (M' + 11) / (δ * |w|) * (|w| * |a ⬝ᵥ ![1, σ]|) := by gcongr
  have hΛt : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 → |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| :=
    fun j q hq => hrow q.1 (hfacts j q hq).1 (hfacts j q hq).2
  have hΛe : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 →
      |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)| := fun i q hq =>
    hrow q.1 (fun _ => (hfe i q hq).1) (hfe i q hq).2
  have hdet : (1 - C.s) * |w| ≤ |(C.mp S Q2 - C.mp S Q1) 0 * qS.1 1 -
      qS.1 0 * (C.mp S Q2 - C.mp S Q1) 1| := by
    rw [C.mp_sub, hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : (1 - C.s) * (w * 1) * -1 - σ * ((1 - C.s) * (w * σ)) =
        -((1 - C.s) * w * (1 + σ ^ 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos h1s,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    have := mul_nonneg (mul_nonneg h1s.le hw0.le) (sq_nonneg σ)
    nlinarith [this]
  have hJ : 0 < |(Q2 - Q1) 0 * qS.1 1 - qS.1 0 * (Q2 - Q1) 1| := by
    rw [hd, hn]
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
    have e : w * 1 * -1 - σ * (w * σ) = -(w * (1 + σ ^ 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + σ ^ 2)]
    positivity
  have hface := facing hC hqS hQ1 hQ2 hQ1e hQ2e hJ ht hA0 hA hΛt hΛe hΛ0
  have hγ0 : 0 ≤ C.gC S A t w δ M' := by
    unfold gC
    have : 0 ≤ ∑ k, ((C.obs S k).length : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have hγ : volume {u ∈ Icc (0 : ℝ) 1 |
      ¬ Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 t u} ≤
      ENNReal.ofReal (C.gC S A t w δ M') := by
    refine hface.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold gC
    gcongr
  have hQ : Q1 ≠ Q2 := by
    intro e
    rw [e, sub_self] at hd
    have := congrFun hd 0
    simp at this
    exact hw this.symm
  have huniq' : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) = 0 → q.1 ⬝ᵥ qS.1 < 0 →
      j = U ∧ q = qU := by
    intro j hj q hq h0 hneg
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    have h0' : q.1 ⬝ᵥ ![1, σ] = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h hw
      · exact h
    rw [hn] at hneg
    exact huniq j hj q hq h0' hneg
  have hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) = 0 → ¬ q.1 ⬝ᵥ qS.1 < 0 := by
    intro i q hq h0
    exfalso
    have := (hfe i q hq).1
    rw [hd, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hw h
    · rw [h, abs_zero] at this; linarith
  obtain ⟨g1, g2, g3⟩ := glue hC hqS hQ hQ1e hQ2e hUline huniq' hext hγ0 hγ1 hγ
  have hdn : (Q2 - Q1) ⬝ᵥ qS.1 = 0 := by
    rw [hd, hn, smul_dotProduct, smul_eq_mul, dot_vec]
    simp only [cons_val_zero, cons_val_one]; ring
  have hd0 : Q2 - Q1 ≠ 0 := sub_ne_zero.2 hQ.symm
  have hn0 : qS.1 ≠ 0 := by
    rw [hn]; intro h; have := congrFun h 1; simp at this
  have hdd' := dot_self_pos hd0
  have hnn' := dot_self_pos hn0
  have hdec := decomp2 hdn hd0 hn0 (C.t U - C.t S + C.s • (C.c U - C.c S))
  intro i
  have hσ0 := abs_nonneg σ
  have hdi : |(Q2 - Q1) i| ≤ |w| * (1 + |σ|) := by
    rw [hd]
    fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, mul_one, abs_mul]
    · nlinarith [abs_nonneg w]
    · nlinarith [abs_nonneg w]
  have hni : |qS.1 i| ≤ 1 + |σ| := by
    rw [hn]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one]
    · linarith
    · rw [abs_neg, abs_one]; linarith
  rw [hdec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have f1 : |(Q2 - Q1) ⬝ᵥ (C.t U - C.t S + C.s • (C.c U - C.c S))| /
      ((Q2 - Q1) ⬝ᵥ (Q2 - Q1)) ≤ C.gC S A t w δ M' := by
    rw [div_le_iff₀ hdd']
    refine g1.trans ?_
    have : (1 - C.s) * ((Q2 - Q1) ⬝ᵥ (Q2 - Q1)) ≤ (Q2 - Q1) ⬝ᵥ (Q2 - Q1) := by nlinarith
    exact mul_le_mul_of_nonneg_left this hγ0
  have f2 : qS.1 ⬝ᵥ (C.t U - C.t S + C.s • (C.c U - C.c S)) / (qS.1 ⬝ᵥ qS.1) ≤ t := by
    rw [div_le_iff₀ hnn']; exact g3
  have e1 := mul_le_mul f1 hdi (abs_nonneg _) hγ0
  have e2 := mul_le_mul f2 hni (abs_nonneg _) ht.le
  rw [← abs_of_pos hdd', ← abs_div, ← abs_mul] at e1
  rw [← abs_of_nonneg (div_nonneg g2 hnn'.le), ← abs_mul] at e2
  have hX : 0 ≤ C.gC S A t w δ M' * |w| + t := by positivity
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C.gC S A t w δ M' * (|w| * (1 + |σ|)) + t * (1 + |σ|) := add_le_add e1 e2
    _ = (1 + |σ|) * (C.gC S A t w δ M' * |w| + t) := by ring
    _ ≤ Kσ * (C.gC S A t w δ M' * |w| + t) := mul_le_mul_of_nonneg_right hKσ hX

end Cfg

/-! ## What the cut side of a junction sees -/

/-- A row normal `(x, y)` of moderate size, `δ` away from the direction `(1, -l)`. -/
theorem jn_num {M δ l x y : ℝ} {X : Prop} (hM : 2 ≤ M) (hδ0 : 0 < δ) (hl : 1 ≤ l)
    (hlM : l ≤ M) (hx : |x| ≤ M) (hy : |y| ≤ M) (hd : δ ≤ |x * 1 + y * -l|) :
    ((![x, y] : P) ⬝ᵥ ![1, -l] ≠ 0 → δ ≤ |(![x, y] : P) ⬝ᵥ ![1, -l]|) ∧
      |(![x, y] : P) ⬝ᵥ ![-l, -1]| ≤ M ^ 2 + 12 * M + 16 ∧
      ((![x, y] : P) ⬝ᵥ ![1, -l] = 0 → (![x, y] : P) ⬝ᵥ ![-l, -1] < 0 → X) := by
  simp only [dot_vec, cons_val_zero, cons_val_one]
  refine ⟨fun _ => hd, ?_, fun h0 _ => ?_⟩
  · have h1 : |x * -l| ≤ M * M := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < l)]
      exact mul_le_mul hx hlM (by linarith) (by linarith)
    have h2 : |y * -1| ≤ M := by rw [mul_neg_one, abs_neg]; exact hy
    calc |x * -l + y * -1| ≤ |x * -l| + |y * -1| := abs_add_le _ _
      _ ≤ M * M + M := add_le_add h1 h2
      _ ≤ M ^ 2 + 12 * M + 16 := by nlinarith
  · rw [h0, abs_zero] at hd; exact absurd hd (not_le.2 hδ0)

open Tg in
/-- **What the cut side of a junction sees.** Every template row is at least `δ` away from the
direction `(1, -λ)` of the cut, or parallel to it; the parallel row facing the cut side of the
upper-right cell is the cut side of the lower-left cell. -/
theorem PT.jn_facts {π : PT} {M gm δ : ℝ} (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hAn : π.AncOK M δ) {rr ss : ℕ} (hJ : π.Jn rr ss) {j : PPc π} {q : P × ℝ}
    (hq : q ∈ π.L0 j) :
    (q.1 ⬝ᵥ ![1, -π.g.lam rr ss] ≠ 0 → δ ≤ |q.1 ⬝ᵥ ![1, -π.g.lam rr ss]|) ∧
      |q.1 ⬝ᵥ ![-π.g.lam rr ss, -1]| ≤ M ^ 2 + 12 * M + 16 ∧
      (q.1 ⬝ᵥ ![1, -π.g.lam rr ss] = 0 → q.1 ⬝ᵥ ![-π.g.lam rr ss, -1] < 0 →
        ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) + 1 = ss ∧ (k 1 : ℕ) + 1 = rr ∧
          q = π.g.TR (k 0) (k 1)) := by
  obtain ⟨T, hTn, hI⟩ := census hT hq
  have hM := hS.M2
  have hδ0 := hK.δ0
  have hδ8 := hK.δ8
  have hl1 := hK.lam1 rr ss hJ
  have hlM := (hS.lam rr ss hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2).2
  have J := fun (x y : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M)
      (hd : δ ≤ |x * 1 + y * -π.g.lam rr ss|) =>
    jn_num (X := ∃ k : Cell π.g.D, j = .cell k ∧ (k 0 : ℕ) + 1 = ss ∧ (k 1 : ℕ) + 1 = rr ∧
      q = π.g.TR (k 0) (k 1)) hM hδ0 hl1 hlM hx hy hd
  have h1 : |(1 : ℝ)| ≤ M := by rw [abs_one]; linarith
  have hm1 : |(-1 : ℝ)| ≤ M := by rw [abs_neg, abs_one]; linarith
  have h0 : |(0 : ℝ)| ≤ M := by rw [abs_zero]; linarith
  have hb : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → |x| ≤ M ∧ |-x| ≤ M := fun x h0 h2 =>
    ⟨by rw [abs_of_nonneg h0]; linarith, by rw [abs_neg, abs_of_nonneg h0]; linarith⟩
  have hla : ∀ a : ℝ, 0 ≤ a → a * M ≤ 1 / 2 → a * π.g.lam rr ss ≤ 1 / 2 := fun a ha haM => by
    nlinarith [mul_le_mul_of_nonneg_left hlM ha]
  have hla0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ a * π.g.lam rr ss := fun a ha => by
    have : 0 ≤ π.g.lam rr ss := by linarith
    positivity
  rw [hTn]
  cases T with
  | ax v =>
    fin_cases v
    · exact J 1 0 h1 h0 (le_abs.2 (Or.inl (by linarith)))
    · exact J (-1) 0 hm1 h0 (le_abs.2 (Or.inr (by linarith)))
    · exact J 0 1 h0 h1 (le_abs.2 (Or.inr (by linarith)))
    · exact J 0 (-1) h0 hm1 (le_abs.2 (Or.inl (by linarith)))
  | hyp =>
    simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
    refine ⟨fun _ => le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩,
      fun h _ => absurd h (by intro h'; linarith)⟩
  | bl r' s' =>
    obtain ⟨k, -, hk0, hk1, hr, hs, -⟩ := hI
    have hJ' : π.Jn r' s' :=
      ⟨hr, by rw [← hk1]; exact (k 1).isLt, hs, by rw [← hk0]; exact (k 0).isLt⟩
    obtain ⟨l0, lM⟩ := hS.lam r' s' hJ'.1 hJ'.2.1 hJ'.2.2.1 hJ'.2.2.2
    by_cases e : r' = rr ∧ s' = ss
    · obtain ⟨rfl, rfl⟩ := e
      simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
      refine ⟨fun h => absurd (by ring) h, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
        fun _ h => absurd h (by nlinarith)⟩
    · have hne : rr ≠ r' ∨ ss ≠ s' := by
        by_contra hc
        push Not at hc
        exact e ⟨hc.1.symm, hc.2.symm⟩
      have := hK.lamI rr ss r' s' hJ hJ' hne
      refine J (-π.g.lam r' s') (-1) (by rw [abs_neg, abs_of_pos l0]; exact lM) hm1 ?_
      rwa [show -π.g.lam r' s' * 1 + -1 * -π.g.lam rr ss = π.g.lam rr ss - π.g.lam r' s' by ring]
  | tr r' s' =>
    have hI' := hI
    obtain ⟨k, -, hk0, hk1, hr, hs, -⟩ := hI'
    have hJ' : π.Jn r' s' := ⟨by omega, hr, by omega, hs⟩
    obtain ⟨l0, lM⟩ := hS.lam r' s' hJ'.1 hJ'.2.1 hJ'.2.2.1 hJ'.2.2.2
    by_cases e : r' = rr ∧ s' = ss
    · obtain ⟨rfl, rfl⟩ := e
      simp only [nrm, dot_vec, cons_val_zero, cons_val_one]
      refine ⟨fun h => absurd (by ring) h, abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun _ _ => ?_⟩
      obtain ⟨k, hj, h0, h1, -, -, hq⟩ := hI
      exact ⟨k, hj, h0, h1, hq⟩
    · have hne : rr ≠ r' ∨ ss ≠ s' := by
        by_contra hc
        push Not at hc
        exact e ⟨hc.1.symm, hc.2.symm⟩
      have := hK.lamI rr ss r' s' hJ hJ' hne
      refine J (π.g.lam r' s') 1 (by rw [abs_of_pos l0]; exact lM) h1 ?_
      rwa [show π.g.lam r' s' * 1 + 1 * -π.g.lam rr ss = -(π.g.lam rr ss - π.g.lam r' s') by ring,
        abs_neg]
  | cLlo i =>
    obtain ⟨a0, -, a5⟩ := hAn.aL i
    have := hla0 _ (by linarith : (0 : ℝ) ≤ π.g.aL i)
    exact J (-1) (π.g.aL i) hm1 (hb _ (by linarith) (by linarith)).1
      (le_abs.2 (Or.inr (by linarith)))
  | cLup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have := hla _ (by linarith) aM
    exact J (-1) (-π.g.aL i) hm1 (hb _ (by linarith) (by linarith)).2
      (le_abs.2 (Or.inr (by linarith)))
  | cRlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have := hla _ (by linarith) aM
    exact J 1 (π.g.aR i) h1 (hb _ (by linarith) (by linarith)).1
      (le_abs.2 (Or.inl (by linarith)))
  | cRup i =>
    obtain ⟨a0, -, a5⟩ := hAn.aR i
    have := hla0 _ (by linarith : (0 : ℝ) ≤ π.g.aR i)
    exact J 1 (-π.g.aR i) h1 (hb _ (by linarith) (by linarith)).2
      (le_abs.2 (Or.inl (by linarith)))
  | aLlo i =>
    obtain ⟨a0, -, a5⟩ := hAn.aL i
    have := hla0 _ (by linarith : (0 : ℝ) ≤ π.g.aL i)
    exact J 1 (-π.g.aL i) h1 (hb _ (by linarith) (by linarith)).2
      (le_abs.2 (Or.inl (by linarith)))
  | aLup i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aL i
    have := hla _ (by linarith) aM
    exact J 1 (π.g.aL i) h1 (hb _ (by linarith) (by linarith)).1
      (le_abs.2 (Or.inl (by linarith)))
  | aRlo i =>
    obtain ⟨a0, aM, a5⟩ := hAn.aR i
    have := hla _ (by linarith) aM
    exact J (-1) (-π.g.aR i) hm1 (hb _ (by linarith) (by linarith)).2
      (le_abs.2 (Or.inr (by linarith)))
  | aRup i =>
    obtain ⟨a0, -, a5⟩ := hAn.aR i
    have := hla0 _ (by linarith : (0 : ℝ) ≤ π.g.aR i)
    exact J (-1) (π.g.aR i) hm1 (hb _ (by linarith) (by linarith)).1
      (le_abs.2 (Or.inr (by linarith)))
  | slot b =>
    obtain ⟨g3, gM⟩ := hS.sg b
    have : |π.sg b| ≤ M := by rw [abs_of_pos (by linarith)]; exact gM
    exact J (π.sg b) (-1) this hm1 (le_abs.2 (Or.inl (by linarith)))
  | plg b =>
    obtain ⟨g3, gM⟩ := hS.sg b
    have : |-π.sg b| ≤ M := by rw [abs_neg, abs_of_pos (by linarith)]; exact gM
    exact J (-π.sg b) 1 this h1 (le_abs.2 (Or.inr (by linarith)))
  | cLi c =>
    obtain ⟨c0, c2⟩ := hK.gL c
    have := hK.δg
    exact J (-π.gL c) 1 (hb _ (by linarith) (by linarith)).2 h1
      (le_abs.2 (Or.inr (by linarith)))
  | cLo c =>
    obtain ⟨c0, c2⟩ := hK.fL c
    exact J (π.fL c) 1 (hb _ (by linarith) (by linarith)).1 h1
      (le_abs.2 (Or.inr (by linarith)))
  | cRi c =>
    obtain ⟨c0, c2⟩ := hK.gR c
    have := hK.δg
    exact J (π.gR c) 1 (hb _ (by linarith) (by linarith)).1 h1
      (le_abs.2 (Or.inr (by linarith)))
  | cRo c =>
    obtain ⟨c0, c2⟩ := hK.fR c
    exact J (-π.fR c) 1 (hb _ (by linarith) (by linarith)).2 h1
      (le_abs.2 (Or.inr (by linarith)))
  | tLi c =>
    obtain ⟨c0, c2⟩ := hK.gL c
    have := hK.δg
    exact J (π.gL c) (-1) (hb _ (by linarith) (by linarith)).1 hm1
      (le_abs.2 (Or.inl (by linarith)))
  | tLo c =>
    obtain ⟨c0, c2⟩ := hK.fL c
    exact J (-π.fL c) (-1) (hb _ (by linarith) (by linarith)).2 hm1
      (le_abs.2 (Or.inl (by linarith)))
  | tRi c =>
    obtain ⟨c0, c2⟩ := hK.gR c
    have := hK.δg
    exact J (-π.gR c) (-1) (hb _ (by linarith) (by linarith)).2 hm1
      (le_abs.2 (Or.inl (by linarith)))
  | tRo c =>
    obtain ⟨c0, c2⟩ := hK.fR c
    exact J (π.fR c) (-1) (hb _ (by linarith) (by linarith)).1 hm1
      (le_abs.2 (Or.inl (by linarith)))

theorem PT.jn_ext {π : PT} {M δ l : ℝ} (hM : 2 ≤ M) (hδ : δ ≤ 1) (hl : 1 ≤ l) (hlM : l ≤ M)
    (i : Fin 3) {q : P × ℝ} (hq : q ∈ π.ext i) :
    δ ≤ |q.1 ⬝ᵥ ![1, -l]| ∧ |q.1 ⬝ᵥ ![-l, -1]| ≤ M ^ 2 + 12 * M + 5 + 11 := by
  fin_cases i <;> simp only [PT.ext, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, List.mem_singleton] at hq <;> subst hq <;>
    simp only [dot_vec, cons_val_zero, cons_val_one]
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inl (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  · exact ⟨le_abs.2 (Or.inr (by linarith)), abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-! ## The cut side of a junction -/

/-- The two ends of the cut side at the junction `(rr, ss)` lie in the full cell `(ss, rr)`. -/
theorem PT.diag_corners {π : PT} {β : ℝ} (hG : GridOK π.g β) {rr ss : ℕ} (hr1 : 1 ≤ rr)
    (hrH : rr < π.g.H) (hs1 : 1 ≤ ss) (hsW : ss < π.g.W) {y : P}
    (hy : (y 0 = π.g.X rr ss ∧ y 1 = π.g.Y rr (ss - 1)) ∨
      (y 0 = π.g.X (rr - 1) ss ∧ y 1 = π.g.Y rr ss)) :
    y ∈ HSet (π.g.full ss rr) := by
  have hw0 := hG.stag rr ss hr1 hrH hs1 hsW
  have hY := hG.stagY rr ss hr1 hrH hs1 hsW
  have hl0 := hG.lam_pos rr ss hr1 hrH hs1 hsW
  have hβ := hG.β_lt
  have hlw := mul_pos hl0 hw0
  have x2 := abs_le.1 (hG.nearX (rr - 1) ss hsW.le)
  have x3 := abs_le.1 (hG.nearX rr (ss + 1) (by omega))
  have x4 := abs_le.1 (hG.nearX rr ss hsW.le)
  have y2 := abs_le.1 (hG.nearY rr (ss - 1) hrH.le)
  have y3 := abs_le.1 (hG.nearY (rr + 1) ss (by omega))
  have y4 := abs_le.1 (hG.nearY rr ss hrH.le)
  push_cast at x3 y3
  have hy0 : π.g.X rr ss ≤ y 0 ∧ y 0 ≤ ss + β := by
    rcases hy with ⟨e0, -⟩ | ⟨e0, -⟩ <;> rw [e0] <;> constructor <;> linarith
  have hy1 : π.g.Y rr ss ≤ y 1 ∧ y 1 ≤ rr + β := by
    rcases hy with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e1] <;> constructor <;> linarith
  have hbl : π.g.lam rr ss * π.g.X rr ss + π.g.Y rr (ss - 1) ≤ π.g.lam rr ss * y 0 + y 1 := by
    rcases hy with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
    exact le_of_eq (by linear_combination hY)
  rw [Tmpl.mem_full]
  refine ⟨hy0.1, by linarith, hy1.1, by linarith, fun _ _ => hbl, fun h1 h2 => ?_⟩
  have hl' := hG.lam_pos (rr + 1) (ss + 1) (by omega) h1 (by omega) h2
  have x5 := abs_le.1 (hG.nearX (rr + 1) (ss + 1) (by omega))
  push_cast at x5
  have m1 : π.g.lam (rr + 1) (ss + 1) * y 0 ≤
      π.g.lam (rr + 1) (ss + 1) * π.g.X (rr + 1) (ss + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hl'.le
  linarith

/-- **The cut side of the upper-right cell is whole.** Its two ends lie in the cell, notches
included: the anchor notches of the last column sit a fifth of a row away from the cut side, and the
cut rows of the top row run near the top of the grid. -/
theorem PT.mem_cell_jn {π : PT} {M gm δ β : ℝ} (hT : π.g.nT = 0) (hG : GridOK π.g β)
    (hS : π.Sep M) (hK : π.CutOK gm δ) {rr ss : ℕ} (hJ : π.Jn rr ss) {b : Cell π.g.D}
    (hb0 : (b 0 : ℕ) = ss) (hb1 : (b 1 : ℕ) = rr) {y : P}
    (hy : (y 0 = π.g.X rr ss ∧ y 1 = π.g.Y rr (ss - 1)) ∨
      (y 0 = π.g.X (rr - 1) ss ∧ y 1 = π.g.Y rr ss)) :
    y ∈ HSet (π.L0 (.cell b)) := by
  obtain ⟨hr1, hrH, hs1, hsW⟩ := hJ
  have hfull := PT.diag_corners hG hr1 hrH hs1 hsW hy
  have hβ := hG.β_lt
  have hβ0 := hG.β0
  have hx : (ss : ℝ) - β ≤ y 0 ∧ y 0 ≤ ss + β := by
    have x1 := abs_le.1 (hG.nearX rr ss hsW.le)
    have x2 := abs_le.1 (hG.nearX (rr - 1) ss hsW.le)
    rcases hy with ⟨e0, -⟩ | ⟨e0, -⟩ <;> rw [e0] <;> constructor <;> linarith
  have hyy : (rr : ℝ) - β ≤ y 1 ∧ y 1 ≤ rr + β := by
    have y1 := abs_le.1 (hG.nearY rr (ss - 1) hrH.le)
    have y2 := abs_le.1 (hG.nearY rr ss hrH.le)
    rcases hy with ⟨-, e1⟩ | ⟨-, e1⟩ <;> rw [e1] <;> constructor <;> linarith
  rw [PT.L0, PT.mem_cell, Tmpl.mem_cell, hb0, hb1]
  refine ⟨⟨hfull, fun q hq => ?_⟩, fun q hq => ?_⟩
  · rcases Tmpl.mem_extra_iff.1 hq with ⟨i, hi⟩ | ⟨j, -⟩
    · obtain ⟨a0, a3⟩ := hS.aR i
      rcases hi with ⟨hs, -, -⟩ | ⟨hs, -, -⟩ | ⟨hs, hr, rfl⟩ | ⟨hs, hr, rfl⟩
      · omega
      · omega
      · have hW : (ss : ℝ) + 1 = π.g.W := by exact_mod_cast hs
        have hY := abs_le.1 (hG.nearY (π.g.ar i) (π.g.W - 1) (by omega))
        have har : (π.g.ar i : ℝ) = rr + 1 := by exact_mod_cast hr
        rw [har] at hY
        simp only [Tmpl.cutRlo, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hyy.2 a0, mul_le_mul_of_nonneg_left hY.1 a0,
          mul_le_mul_of_nonneg_left hβ0 a0]
      · have hW : (ss : ℝ) + 1 = π.g.W := by exact_mod_cast hs
        have hY := abs_le.1 (hG.nearY (π.g.ar i) (π.g.W - 1) (by omega))
        have har : (π.g.ar i : ℝ) = rr := by exact_mod_cast hr
        rw [har] at hY
        simp only [Tmpl.cutRup, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hyy.1 a0, mul_le_mul_of_nonneg_left hY.2 a0,
          mul_le_mul_of_nonneg_left hβ0 a0]
    · have := j.2; omega
  · rcases PT.mem_extraP_iff.1 hq with ⟨-, -, hr, -, -⟩ | ⟨c, hc⟩
    · omega
    · have hcc2 := hK.cc2 c
      have hccW := hK.ccW c
      have hHr : (rr : ℝ) + 1 = π.H := by
        rcases hc with ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ <;>
          (simp only [PT.H]; exact_mod_cast hr)
      have gL := PT.XT_gap hG (s := π.cc c) (by omega) (by omega)
      have gR := PT.XT_gap hG (s := π.cc c + 1) (by omega) (by omega)
      rw [show π.cc c + 1 - 1 = π.cc c by omega] at gR
      obtain ⟨l0, l8⟩ := hK.gL c
      obtain ⟨r0, r8⟩ := hK.gR c
      obtain ⟨f0, f2⟩ := hK.fL c
      obtain ⟨e0, e2⟩ := hK.fR c
      have hδ0 := hK.δ0
      have hδg := hK.δg
      have hdL : π.dL c ≤ π.gL c * (1 + 2 * β) := by
        unfold PT.dL; exact mul_le_mul_of_nonneg_left gL.2 (by linarith)
      have hdR : π.dR c ≤ π.gR c * (1 + 2 * β) := by
        unfold PT.dR; exact mul_le_mul_of_nonneg_left gR.2 (by linarith)
      have hXT : ∀ s, s ≤ π.g.W → |π.XT s - s| ≤ β := fun s hs => hG.nearX _ s hs
      rcases hc with ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩ | ⟨-, hs, rfl⟩
      · -- the outer side of the left triangle
        have hX := abs_le.1 (hXT (π.cc c - 1) (by omega))
        have e : ((π.cc c - 1 : ℕ) : ℝ) = ss + 1 := by
          rw [show π.cc c - 1 = ss + 1 by omega]; push_cast; ring
        rw [e] at hX
        simp only [PT.cutLo, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hx.2 (by linarith : (0 : ℝ) ≤ π.fL c),
          mul_le_mul_of_nonneg_left hX.1 (by linarith : (0 : ℝ) ≤ π.fL c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.fL c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.gL c)]
      · -- the inner side of the left triangle
        have hX := abs_le.1 (hXT (π.cc c - 1) (by omega))
        have e : ((π.cc c - 1 : ℕ) : ℝ) = ss := by
          rw [show π.cc c - 1 = ss by omega]
        rw [e] at hX
        simp only [PT.cutLi, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hx.1 (by linarith : (0 : ℝ) ≤ π.gL c),
          mul_le_mul_of_nonneg_left hX.2 (by linarith : (0 : ℝ) ≤ π.gL c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.gL c)]
      · -- the inner side of the right triangle
        have hX := abs_le.1 (hXT (π.cc c + 1) (by omega))
        have e : ((π.cc c + 1 : ℕ) : ℝ) = ss + 1 := by
          rw [hs]; push_cast; ring
        rw [e] at hX
        simp only [PT.cutRi, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hx.2 (by linarith : (0 : ℝ) ≤ π.gR c),
          mul_le_mul_of_nonneg_left hX.1 (by linarith : (0 : ℝ) ≤ π.gR c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.gR c)]
      · -- the outer side of the right triangle
        have hX := abs_le.1 (hXT (π.cc c + 1) (by omega))
        have e : ((π.cc c + 1 : ℕ) : ℝ) = ss := by
          rw [show π.cc c + 1 = ss by omega]
        rw [e] at hX
        simp only [PT.cutRo, dot_vec]
        nlinarith [mul_le_mul_of_nonneg_left hx.1 (by linarith : (0 : ℝ) ≤ π.fR c),
          mul_le_mul_of_nonneg_left hX.2 (by linarith : (0 : ℝ) ≤ π.fR c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.fR c),
          mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ π.gR c)]

/-- The cut side of the lower-left cell lies on the cut line, between the two ends. -/
theorem PT.diag_line {π : PT} {β : ℝ} (hG : GridOK π.g β) {rr ss : ℕ} (hr1 : 1 ≤ rr)
    (hrH : rr < π.g.H) (hs1 : 1 ≤ ss) (hsW : ss < π.g.W) (a : Cell π.g.D)
    (ha0 : (a 0 : ℕ) + 1 = ss) (ha1 : (a 1 : ℕ) + 1 = rr) :
    ∀ x ∈ HSet (π.L0 (.cell a)), (π.g.TR (a 0) (a 1)).1 ⬝ᵥ x = (π.g.TR (a 0) (a 1)).2 →
      (π.g.BL ss rr).1 ⬝ᵥ x = (π.g.BL ss rr).2 ∧
      (![π.g.X (rr - 1) ss, π.g.Y rr ss] - ![π.g.X rr ss, π.g.Y rr (ss - 1)] : P) ⬝ᵥ
          ![π.g.X rr ss, π.g.Y rr (ss - 1)] ≤
        (![π.g.X (rr - 1) ss, π.g.Y rr ss] - ![π.g.X rr ss, π.g.Y rr (ss - 1)] : P) ⬝ᵥ x ∧
      (![π.g.X (rr - 1) ss, π.g.Y rr ss] - ![π.g.X rr ss, π.g.Y rr (ss - 1)] : P) ⬝ᵥ x ≤
        (![π.g.X (rr - 1) ss, π.g.Y rr ss] - ![π.g.X rr ss, π.g.Y rr (ss - 1)] : P) ⬝ᵥ
          ![π.g.X (rr - 1) ss, π.g.Y rr ss] := by
  intro x hx hline
  have hw0 := hG.stag rr ss hr1 hrH hs1 hsW
  have hY := hG.stagY rr ss hr1 hrH hs1 hsW
  have hl0 := hG.lam_pos rr ss hr1 hrH hs1 hsW
  set lam := π.g.lam rr ss with hlam
  set w := π.g.X (rr - 1) ss - π.g.X rr ss with hw
  obtain ⟨hb1', hb2', hb3'⟩ := PT.cell_box hx
  have e0 : (a 0 : ℕ) = ss - 1 := by omega
  have e1 : (a 1 : ℕ) = rr - 1 := by omega
  rw [e0, e1] at hb1'
  rw [e1, ha0] at hb2'
  rw [ha1, e0] at hb3'
  simp only [Tmpl.TR, dot_vec] at hline
  rw [e0, e1, show rr - 1 + 1 = rr by omega, show ss - 1 + 1 = ss by omega, ← hlam] at hline
  have hl : x 1 = π.g.Y rr (ss - 1) - lam * (x 0 - π.g.X rr ss) := by linarith
  have hx0 : π.g.X rr ss ≤ x 0 := by
    by_contra hc
    push Not at hc
    have : 0 < lam * (π.g.X rr ss - x 0) := mul_pos hl0 (by linarith)
    linarith
  have hdiff : (![π.g.X (rr - 1) ss, π.g.Y rr ss] - ![π.g.X rr ss, π.g.Y rr (ss - 1)] : P) =
      ![w, -(lam * w)] := by
    ext i; fin_cases i
    · simp [hw]
    · show π.g.Y rr ss - π.g.Y rr (ss - 1) = -(lam * w)
      linarith
  rw [hdiff]
  simp only [Tmpl.BL, dot_vec, cons_val_zero, cons_val_one]
  refine ⟨by rw [hl, ← hlam]; ring, ?_, ?_⟩
  · rw [hl]
    have : 0 ≤ w * (1 + lam ^ 2) * (x 0 - π.g.X rr ss) := by
      apply mul_nonneg (by positivity); linarith
    nlinarith
  · rw [hl]
    have : 0 ≤ w * (1 + lam ^ 2) * (π.g.X (rr - 1) ss - x 0) := by
      apply mul_nonneg (by positivity); linarith
    have hYs : π.g.Y rr ss = π.g.Y rr (ss - 1) - lam * w := by linarith
    rw [hYs]
    nlinarith

namespace Cfg

variable {π : PT} {C : Cfg π} {r M gm δ β : ℝ}

/-- **Diagonal neighbours move together.** At every junction the lower-left and the upper-right
cells are glued along their common cut side. -/
theorem jn_glue (hC : C.OK r) (hS : π.Sep M) (hT : π.g.nT = 0) (hK : π.CutOK gm δ)
    (hAn : π.AncOK M δ) (hG : GridOK π.g β) {rr ss : ℕ} (hJ : π.Jn rr ss) (a b : Cell π.g.D)
    (ha0 : (a 0 : ℕ) + 1 = ss) (ha1 : (a 1 : ℕ) + 1 = rr) (hb0 : (b 0 : ℕ) = ss)
    (hb1 : (b 1 : ℕ) = rr) {t A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hγ1 : C.gC (.cell b) A t (π.g.X (rr - 1) ss - π.g.X rr ss) δ (M ^ 2 + 12 * M + 5) < 1) :
    ∀ i, |(C.t (.cell a) - C.t (.cell b) + C.s • (C.c (.cell a) - C.c (.cell b))) i| ≤
      (1 + M) * (C.gC (.cell b) A t (π.g.X (rr - 1) ss - π.g.X rr ss) δ (M ^ 2 + 12 * M + 5) *
        |π.g.X (rr - 1) ss - π.g.X rr ss| + t) := by
  have hJ' := hJ
  obtain ⟨hr1, hrH, hs1, hsW⟩ := hJ'
  have hl1 := hK.lam1 rr ss hJ
  have hlM := (hS.lam rr ss hr1 hrH hs1 hsW).2
  have hM := hS.M2
  have hδ0 := hK.δ0
  have hδ8 := hK.δ8
  have hw0 := hG.stag rr ss hr1 hrH hs1 hsW
  have hY := hG.stagY rr ss hr1 hrH hs1 hsW
  have hQ1 := PT.mem_cell_jn hT hG hS hK hJ hb0 hb1
    (y := ![π.g.X rr ss, π.g.Y rr (ss - 1)]) (Or.inl ⟨rfl, rfl⟩)
  have hQ2 := PT.mem_cell_jn hT hG hS hK hJ hb0 hb1
    (y := ![π.g.X (rr - 1) ss, π.g.Y rr ss]) (Or.inr ⟨rfl, rfl⟩)
  refine glue_mod hC (σ := -π.g.lam rr ss) (δ := δ) (M' := M ^ 2 + 12 * M + 5) hδ0
    (by positivity) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    (fun j q hq => by
      have h := PT.jn_facts hS hT hK hAn hJ hq
      exact ⟨h.1, by linarith [h.2.1]⟩)
    (fun i q hq => PT.jn_ext hM (by linarith) hl1 hlM i hq)
    (S := .cell b) (U := .cell a) (qS := π.g.BL ss rr) (qU := π.g.TR (a 0) (a 1))
    (Q1 := ![π.g.X rr ss, π.g.Y rr (ss - 1)]) (Q2 := ![π.g.X (rr - 1) ss, π.g.Y rr ss])
    (w := π.g.X (rr - 1) ss - π.g.X rr ss)
    ?_ rfl hQ1 hQ2 ?_ ?_ hw0.ne' ?_ (PT.diag_line hG hr1 hrH hs1 hsW a ha0 ha1)
    (fun j _ q hq h0 hneg => ?_) ht hA0 hA hγ1
  · rw [PT.L0, PT.cell, Tmpl.cell, hb0, hb1]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp [Tmpl.full, hr1, hs1]
  · simp only [Tmpl.BL, dot_vec, cons_val_zero, cons_val_one]; ring
  · simp only [Tmpl.BL, dot_vec, cons_val_zero, cons_val_one]
    linear_combination hY
  · ext i
    fin_cases i
    · simp
    · show π.g.Y rr ss - π.g.Y rr (ss - 1) =
        (π.g.X (rr - 1) ss - π.g.X rr ss) * -π.g.lam rr ss
      linear_combination (-1 : ℝ) * hY
  · obtain ⟨k, rfl, h1, h2, rfl⟩ := (PT.jn_facts hS hT hK hAn hJ hq).2.2 h0 hneg
    have hk : k = a := cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
      show (k (Fin.rev 0) : ℕ) = a (Fin.rev 0)
      have : (Fin.rev (0 : Fin 2)) = 1 := rfl
      rw [this]; omega))
    subst hk
    exact ⟨rfl, rfl⟩

end Cfg

end

end Hull.Per
