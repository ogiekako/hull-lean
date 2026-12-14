import Core.Template
import Cham.ChainHull

/-!
# The area core as a core of the template (case (A) of `lem:template`)

The area reduction (`Cham/`) reads a placement as signals `u` of a signal system `S`
(`Cham/Signals`, the area core): linear tests `l.val ε u ≤ 0` and `F`-tests `F (u r) (u t) = 0`.
This file states that reduction as case (A) of the template (`Core.Template`).

* The core. One bit pattern (`Unit`), points `u : ℕ → ℝ`, the violation `viol` (the positive parts
  of the linear tests plus `|F|` of the `F`-tests), no local terms (`G = 0`) and threshold `0`.
  A solution is exactly a solution of the signal system (`sol_iff`).
* The error of a placement. `err = U + Z / 32 + exc k₀`, where `U` is the wall displacement, `Z` the
  lift of the corners, and `exc k₀` the largest excess of a block of the top chain over the nominal
  chain. Each `F`-test is carried by two blocks, one for each sign of `F`, so an `F`-test is paid
  like two one-sided tests and needs no local term.
* The outline bound (`area_lower`): the hull has area at least `outA + I0 + err`.
* The reading (`area_exact`): `err = 0` forces `B = 0` and every excess to vanish, and then the
  signal system holds (`Ineqs.holds`). Case (A) then gives a solution of the core.
-/

namespace Hull.Core.AreaCore

open Hull.Cham Hull.Cham.Sig Hull.Core.Template

/-- The violation of the area core: positive parts of the linear tests plus `|F|` of the
`F`-tests. -/
noncomputable def viol (S : Sys) (ε : ℝ) (u : ℕ → ℝ) : ℝ :=
  (S.lin.map fun l => max 0 (l.val ε u)).sum + (S.fs.map fun p => |F (u p.1) (u p.2)|).sum

theorem viol_nonneg (S : Sys) (ε : ℝ) (u : ℕ → ℝ) : 0 ≤ viol S ε u := by
  unfold viol
  apply add_nonneg
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_left _ _
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _

theorem sum_zero_iff : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) → (l.sum = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | a :: l, h => by
    have ha : 0 ≤ a := h a List.mem_cons_self
    have hl : ∀ x ∈ l, 0 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.sum_cons, add_eq_zero_iff_of_nonneg ha (List.sum_nonneg hl), sum_zero_iff l hl]
    simp

theorem viol_eq_zero {S : Sys} {ε : ℝ} {u : ℕ → ℝ} : viol S ε u = 0 ↔ S.Holds ε u := by
  have h1 : ∀ x ∈ S.lin.map (fun l => max 0 (l.val ε u)), 0 ≤ x := by
    intro x hx
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    exact le_max_left _ _
  have h2 : ∀ x ∈ S.fs.map (fun p => |F (u p.1) (u p.2)|), 0 ≤ x := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _
  unfold viol
  rw [add_eq_zero_iff_of_nonneg (List.sum_nonneg h1) (List.sum_nonneg h2),
    sum_zero_iff _ h1, sum_zero_iff _ h2]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    abs_eq_zero]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun l hl => ?_, b⟩
    have := a l hl
    have := le_max_right 0 (l.val ε u)
    linarith
  · rintro ⟨a, b⟩
    exact ⟨fun l hl => max_eq_left (a l hl), b⟩

/-- The area core of a signal system at `ε`. -/
noncomputable def core (S : Sys) (ε : ℝ) : TCore Unit (ℕ → ℝ) where
  R _ u := viol S ε u
  G _ := 0
  G0 := 0
  R_nonneg _ u := viol_nonneg S ε u

theorem sol_iff {S : Sys} {ε : ℝ} {u : ℕ → ℝ} : (core S ε).Sol () u ↔ S.Holds ε u := by
  show viol S ε u = 0 ∧ (0 : ℝ) ≤ 0 ↔ _
  rw [viol_eq_zero]
  simp

end Hull.Core.AreaCore

namespace Hull.Cham.Lay.Plc

open Sig Hull.Core.Template Hull.Core.AreaCore

variable {S : Sys} {n : ℕ} {hW : WF S n} {τ : ℚ} {hs : Sm S τ τ} {hτ : 0 < τ} {δ : ℝ}
variable (pl : Plc hW hs hτ δ) (hδ0 : 0 ≤ δ) (hδ : 6 * δ < 1 / 2000)
  (hδp : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S → 120 * δ < par S n (rkL S r s))
  (hδa : ∀ i, i < n → 2400 * δ < aL S n i ∧ 2400 * δ < aR S n i)

/-- **The outline bound of the area reduction.** For every block `k` of the top chain, the hull of
a placement has area at least `outA + I0 + (U + Z / 32 + exc k)`. -/
theorem area_lower (hδ1 : δ ≤ 1 / 100) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    {k : ℕ} (hk : k < nB S) :
    ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ +
        ((pl.ineqs hδ0 hδ hδp hδa).U + (pl.ineqs hδ0 hδ hδp hδa).Z / 32 +
          (pl.ineqs hδ0 hδ hδp hδa).exc k)) ≤
      MeasureTheory.volume pl.hull := by
  set I := pl.ineqs hδ0 hδ hδp hδa with hI
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (pl.area_ge hδ0 hδ hδp hδa hδ1 I hI)
  have hT : 16000 * ((nB S : ℝ) + 2) + 4 ≤ (Tb S n : ℝ) := by
    exact_mod_cast Tb_big (S := S) (n := n)
  have hα : (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) ≤ 1 / 32 := by
    have := (Rat.cast_le (K := ℝ)).2 (alpha_small (S := S)); push_cast at this; linarith
  have hlr : I.l ≤ I.rr := by
    have a := I.wl 0 H_pos (by unfold paired; omega)
    have b := I.row_mono (Nat.zero_le (W S - 1)) Wm1_lt (H_pos (n := n))
    have c := I.wr 0 H_pos (by unfold paired; omega)
    linarith
  have hms := max_sum_ge hlr
  have hU0 := Ineqs.U_nonneg (I := I)
  have hZ0 := Ineqs.Z_nonneg (I := I) hW
  have hH : (0 : ℝ) ≤ ((H n : ℝ) + 1) * (I.rr - I.l) / 2 := by
    have : (0 : ℝ) ≤ (H n : ℝ) + 1 := by positivity
    have := mul_nonneg this (sub_nonneg.2 hlr); linarith
  have hT0 : (0 : ℝ) ≤ Tb S n := by
    have : (0 : ℝ) ≤ nB S := by positivity
    linarith
  have p1 : (Tb S n : ℝ) / 2 * (I.U / 2) ≤ (Tb S n : ℝ) / 2 * (max (-I.l) 0 + max I.rr 0) :=
    mul_le_mul_of_nonneg_left (by unfold Ineqs.U; linarith) (by linarith)
  have p2 : (4000 * ((nB S : ℝ) + 2) + 1) * I.U ≤ (Tb S n : ℝ) / 4 * I.U :=
    mul_le_mul_of_nonneg_right (by linarith) hU0
  have p3 : (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) * I.Z ≤ 1 / 32 * I.Z :=
    mul_le_mul_of_nonneg_right hα hZ0
  have eB : 4000 * ((nB S : ℝ) + 2) * I.B =
      4000 * ((nB S : ℝ) + 2) * I.U + (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) * I.Z := by
    unfold Ineqs.B; ring
  have hc := I.chain_total hW hs hδ1 hh hk
  linarith

/-- **Soundness of the area reduction as case (A) of the template.** A placement whose hull has
area at most `outA + I0` gives a solution of the area core at `ε = τ²`. -/
theorem area_exact (hδ1 : δ ≤ 1 / 100) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (harea : MeasureTheory.volume pl.hull ≤ ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ)) :
    (core S ((τ : ℝ) ^ 2)).Sol () (pl.ineqs hδ0 hδ hδp hδa).u := by
  set I := pl.ineqs hδ0 hδ hδp hδa with hI
  obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image (Finset.range (nB S)) I.exc
    ⟨0, Finset.mem_range.2 (nB_pos hW)⟩
  have hk0' := Finset.mem_range.1 hk0
  have hlow := pl.area_lower hδ0 hδ hδp hδa hδ1 hh hk0'
  rw [← hI] at hlow
  have hL : 0 ≤ outA (W S) (H n) (Tb S n) + I0 S τ := add_nonneg outA_nonneg (I0_nonneg hs.τ0)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hL).1 (hlow.trans harea)
  have hU0 := Ineqs.U_nonneg (I := I)
  have hZ0 := Ineqs.Z_nonneg (I := I) hW
  have hex0 := Ineqs.exc_nonneg (I := I) hW hs hh k0
  refine caseA_point (core S ((τ : ℝ) ^ 2)) (b := ()) (z := I.u)
    (Φ := outA (W S) (H n) (Tb S n) + I0 S τ) (L := outA (W S) (H n) (Tb S n) + I0 S τ)
    (pen := I.U + I.Z / 32 + I.exc k0) (κ := 1) (lam := 1) (gh := 0)
    one_pos one_pos (by linarith) le_rfl le_rfl (by simp [core]; linarith) ?_
  intro hE _
  have hU : I.U = 0 := by linarith
  have hZ : I.Z = 0 := by linarith
  have he0 : I.exc k0 = 0 := by linarith
  have hB : I.B = 0 := by unfold Ineqs.B; rw [hU, hZ]; ring
  have he : ∀ k, k < nB S → I.exc k = 0 := fun k hk =>
    le_antisymm ((hmax k (Finset.mem_range.2 hk)).trans he0.le) (Ineqs.exc_nonneg (I := I) hW hs hh k)
  exact ⟨viol_eq_zero.2 (I.holds hW hs hδ1 hh hB he), le_refl _⟩

/-- `area_exact` recovers `Plc.sound`. -/
theorem sound' (hδ1 : δ ≤ 1 / 100) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (harea : MeasureTheory.volume pl.hull ≤ ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ)) :
    S.Holds ((τ : ℝ) ^ 2) (pl.ineqs hδ0 hδ hδp hδa).u :=
  sol_iff.1 (pl.area_exact hδ0 hδ hδp hδa hδ1 hh harea)

end Hull.Cham.Lay.Plc

#print axioms Hull.Cham.Lay.Plc.area_lower
#print axioms Hull.Cham.Lay.Plc.area_exact
