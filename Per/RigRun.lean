import Per.RigNum
import Per.RigGrid

/-!
# The rigidity of the grid

Under the design conditions `PT.Good` and a shrink ratio at most `τ²`, the full cells, each
moved by the translation of its cell, tile the grid region up to `Eb` in `L¹` (`Cfg.Err_num`). The
reversed order of the fillers would leave a region of width `5N/12` for the grid, which is
excluded (`Cfg.not_rev`). In the displayed order every cell is translated by at most `12 Eb`
(`Cfg.grid_rigid`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal symmDiff

noncomputable section

/-- The `L¹` error bound of the full cells. -/
def PT.Eb (π : PT) (M δ τ Vs : ℝ) : ℝ :=
  τ * (36 * π.N ^ 2 * (1 + 4 * Fintype.card (PPc π)) + 192 * π.N * (π.nC + π.g.nA) * π.Kn M δ +
    96 * π.N * π.Kf M) + (π.N ^ 2 + 1) * Vs

namespace PT

variable {π : PT} {β gm δ M wm κ Vs : ℝ}

theorem convex_viol {X : Set P} (hX : Convex ℝ X) (q : P × ℝ) : Convex ℝ (viol X q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hX hx.1 hy.1 ha hb hab, ?_⟩
  have h1 : q.2 < q.1 ⬝ᵥ x := hx.2
  have h2 : q.2 < q.1 ⬝ᵥ y := hy.2
  show q.2 < q.1 ⬝ᵥ (a • x + b • y)
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · have e : q.2 = a * q.2 + b * q.2 := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
  · rw [← ha'] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith

theorem volume_small_le (hP : π.Good β gm δ M wm κ Vs) : volume π.small ≤ ENNReal.ofReal Vs := by
  classical
  have hsub : π.small ⊆ ⋃ j : PPc π, (if j.isSmall then HSet (π.L0 j) else ∅) := by
    rintro y ⟨j, hj, hy⟩
    exact mem_iUnion.2 ⟨j, by rw [if_pos hj]; exact hy⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (le_trans ?_ hP.small))
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> simp

theorem sum_ite_cut' (hP : π.Good β gm δ M wm κ Vs) (c : Fin π.nC) (i : Side) (X : ℝ≥0∞) :
    ∑ k : Cell π.g.D, (if π.IsCut k c i then X else 0) = X := by
  classical
  obtain ⟨a, ha⟩ := exists_cut hP.cut (by have := hP.cov.grid.H3; omega) c i
  rw [Finset.sum_eq_single a (fun k _ hk => if_neg fun hk' => hk (cut_cell_uniq hk' ha))
    (fun h => absurd (Finset.mem_univ a) h), if_pos ha]

theorem sum_ite_ncut' (hP : π.Good β gm δ M wm κ Vs) (z : NtI π) (X : ℝ≥0∞) :
    ∑ k : Cell π.g.D, (if π.IsN k z then X else 0) = X := by
  classical
  obtain ⟨a, ha⟩ := exists_ncut hP.cut hP.anc (by have := hP.cov.grid.H3; omega)
    (by have := hP.cov.grid.W2; omega) z
  rw [Finset.sum_eq_single a (fun k _ hk => if_neg fun hk' => hk (ncut_cell_uniq hk' ha))
    (fun h => absurd (Finset.mem_univ a) h), if_pos ha]

theorem card_NtI : (Fintype.card (NtI π) : ℝ) = 4 * (π.nC + π.g.nA) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card Side = 4 := rfl
  have h2 : Fintype.card ASide = 4 := rfl
  rw [h1, h2]; push_cast; ring

theorem card_cell_N (hP : π.Good β gm δ M wm κ Vs) :
    (Fintype.card (Cell π.g.D) : ℝ) = π.N ^ 2 := by
  rw [GridHyp.card_cell]
  simp only [Tmpl.D, cons_val_zero, cons_val_one, N]
  rw [hP.cov.sq]; ring

theorem measurableSet_box (a0 b0 a1 b1 : ℝ) :
    MeasurableSet {x : P | a0 ≤ x 0 ∧ x 0 ≤ b0 ∧ a1 ≤ x 1 ∧ x 1 ≤ b1} := by
  simp only [setOf_and]
  exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
    ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_pi_apply _)).inter
        (measurableSet_le (measurable_pi_apply _) measurable_const)))

theorem mem_boxD_iff (x : P) (c : Fin 2) :
    x ∈ π.boxD ↔ (x c.rev ∈ Icc 0 π.N ∧ x c ∈ Icc 0 π.N) := by
  fin_cases c <;> simp [boxD] <;> tauto

end PT

namespace Cfg

variable {π : PT} {C : Cfg π} {r β gm δ M wm κ Vs : ℝ}

/-- **The full cells in `L¹`.** -/
theorem Err_num (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2)
    {G' : Set P} {vL vR : P} {Zf : Set P} (hZf : volume Zf = 0)
    (hfill : ∀ x ∉ Zf, ind (HSet π.pocket) x =
      ind G' x + ind (tr (HSet π.fLow) vL) x + ind (tr (HSet π.fRight) vR) x)
    (hL : ∀ i, |(C.t .fLow - vL) i| ≤ τ * π.Kf M)
    (hR : ∀ i, |(C.t .fRight - vR) i| ≤ τ * π.Kf M) :
    Err (fun k : Cell π.g.D => tr (π.fullS k) (C.t (.cell k))) G' ≤
      ENNReal.ofReal (π.Eb M δ τ Vs) := by
  classical
  have hs0 := hC.s0
  have hs2 : C.s ≤ 1 / 2 := by nlinarith
  have hN := hP.N0
  have hN3 := hP.N3
  have hVs := hP.Vs0
  have hKn : 0 ≤ π.Kn M δ := by have := hP.Kc0; unfold PT.Kn; linarith
  have hKf : 0 ≤ π.Kf M := by
    have := π.Rb_nonneg; have := hP.sep.M2
    unfold PT.Kf PT.KH; positivity
  set n : ℝ := (Fintype.card (PPc π) : ℝ) with hn
  -- the pieces
  have h1 : Err (fun j => tr (HSet (π.L0 j)) (C.t j)) (HSet π.pocket) ≤
      ENNReal.ofReal (τ * (36 * π.N ^ 2 * (1 + 4 * n))) := by
    refine (Err_full hC ⟨β, hP.cov⟩ hN fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (volume_L0_le hC hs2 hN k)).trans ?_
    calc ENNReal.ofReal (2 * C.s) * volume (HSet π.pocket) +
          ∑ k, ENNReal.ofReal (2 * C.s) * volume (HSet (π.L0 k))
        ≤ ENNReal.ofReal (2 * C.s) * ENNReal.ofReal (36 * π.N ^ 2) +
          ∑ _k : PPc π, ENNReal.ofReal (2 * C.s) * ENNReal.ofReal (144 * π.N ^ 2) := by
          gcongr with k
          · exact PT.volume_pocket_le hN
          · exact volume_L0_le hC hs2 hN k
      _ = ENNReal.ofReal (2 * C.s * (36 * π.N ^ 2) + n * (2 * C.s * (144 * π.N ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (τ * (36 * π.N ^ 2 * (1 + 4 * n))) := by
          apply ENNReal.ofReal_le_ofReal
          have hsτ : C.s ≤ τ / 2 := by nlinarith
          have hn0 : 0 ≤ n := by positivity
          have : 0 ≤ π.N ^ 2 := sq_nonneg _
          nlinarith [mul_nonneg hn0 this]
  -- the small pieces
  have h2 : ∑ _k : Cell π.g.D, volume π.small ≤ ENNReal.ofReal (π.N ^ 2 * Vs) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card (Cell π.g.D) : ℝ≥0∞) * volume π.small
        ≤ (Fintype.card (Cell π.g.D) : ℝ≥0∞) * ENNReal.ofReal Vs := by
          gcongr; exact PT.volume_small_le hP
      _ = ENNReal.ofReal (π.N ^ 2 * Vs) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            PT.card_cell_N hP]
  -- the notches
  have h3 : ∑ k : Cell π.g.D, ∑ z : PT.NtI π, (if π.IsN k z then
      volume (tr (π.ntN k z) (C.t (.cell k)) ∆ tr (π.ntN k z) (C.t (π.pcN z)))
      else 0) ≤ ENNReal.ofReal (192 * π.N * (π.nC + π.g.nA) * (τ * π.Kn M δ)) := by
    calc _ ≤ ∑ k : Cell π.g.D, ∑ z : PT.NtI π, (if π.IsN k z then
          ENNReal.ofReal (48 * π.N * (τ * π.Kn M δ)) else 0) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun z _ => ?_
          split_ifs with hk
          · refine (vol_tr_le (PT.convex_viol (convex_hSet _) _)
              (PT.measurableSet_ntN k z) (B := 3 * π.N) (fun x hx i => ?_) (by linarith)
              _ _).trans (ENNReal.ofReal_le_ofReal ?_)
            · have := PT.full_sq hP.cov k hx.1
              exact PT.abs_le_of_pocket hN
                (PT.mem_pocket_of_sq this.1 this.2.1 this.2.2.2 this.2.2.1) i
            · have b0 := notch_bnd hC hP hτ hτ2 hs hτc hk 0
              have b1 := notch_bnd hC hP hτ hτ2 hs hτc hk 1
              simp only [Pi.sub_apply] at b0 b1 ⊢
              rw [abs_sub_comm] at b0 b1
              nlinarith
          · exact le_rfl
      _ = ∑ z : PT.NtI π, ENNReal.ofReal (48 * π.N * (τ * π.Kn M δ)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => PT.sum_ite_ncut' hP z _
      _ = ENNReal.ofReal (192 * π.N * (π.nC + π.g.nA) * (τ * π.Kn M δ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), PT.card_NtI]
          congr 1
          ring
  -- the fillers
  have hf : ∀ (j : PPc π) (v : P), j.isSmall = false →
      (∀ i, |(C.t j - v) i| ≤ τ * π.Kf M) →
      volume (tr (HSet (π.L0 j)) v ∆ tr (HSet (π.L0 j)) (C.t j)) ≤
        ENNReal.ofReal (48 * π.N * (τ * π.Kf M)) := by
    intro j v hj hv
    refine (vol_tr_le (convex_hSet _) (isClosed_hSet _).measurableSet (B := 3 * π.N)
      (fun x hx i => PT.abs_le_of_mem hP.cov hP.cut hP.anc hj hx i) (by linarith) _ _).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := hv 0; have := hv 1
    nlinarith
  have h4 := hf .fLow vL rfl hL
  have h5 := hf .fRight vR rfl hR
  simp only [PT.L0] at h4 h5
  refine (PT.Err_cells hP.cov hP.cut hP.anc C.t hZf hfill).trans ?_
  calc _ ≤ ENNReal.ofReal (τ * (36 * π.N ^ 2 * (1 + 4 * n))) +
        (ENNReal.ofReal (π.N ^ 2 * Vs) +
          ENNReal.ofReal (192 * π.N * (π.nC + π.g.nA) * (τ * π.Kn M δ)) +
          ENNReal.ofReal (48 * π.N * (τ * π.Kf M)) + ENNReal.ofReal (48 * π.N * (τ * π.Kf M)) +
          ENNReal.ofReal Vs) := by
        gcongr
        exact hP.small
    _ = ENNReal.ofReal (τ * (36 * π.N ^ 2 * (1 + 4 * n)) + (π.N ^ 2 * Vs +
          192 * π.N * (π.nC + π.g.nA) * (τ * π.Kn M δ) + 48 * π.N * (τ * π.Kf M) +
          48 * π.N * (τ * π.Kf M) + Vs)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ENNReal.ofReal (π.Eb M δ τ Vs) := by
        unfold PT.Eb; congr 1; ring

theorem _root_.Hull.Per.PT.Good.β0 {π : PT} (hP : π.Good β gm δ M wm κ Vs) : 0 ≤ β := hP.cov.grid.β0

theorem _root_.Hull.Per.PT.Good.β200 {π : PT} (hP : π.Good β gm δ M wm κ Vs) : β ≤ 1 / 200 := by
  have h := hP.βN
  have hW : (3 : ℝ) ≤ π.g.W := by have := hP.N3; rwa [PT.N] at this
  have hβ0 := hP.β0
  nlinarith

theorem _root_.Hull.Per.PT.Good.card (hP : π.Good β gm δ M wm κ Vs) :
    2 * β * (Fintype.card (Cell π.g.D) : ℝ) ≤ 1 / 60 ∧
      2 * (2 * β) * (Fintype.card (Cell π.g.D) : ℝ) ≤ 1 / 30 := by
  rw [PT.card_cell_N hP, PT.N]
  have := hP.βN
  constructor <;> nlinarith

theorem Eb_pos (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ) : 0 < π.Eb M δ τ Vs := by
  have hN3 := hP.N3
  have hVs := hP.Vs0
  have hKn : 0 ≤ π.Kn M δ := by have := hP.Kc0; unfold PT.Kn; linarith
  have hKf : 0 ≤ π.Kf M := by
    have := π.Rb_nonneg; have := hP.sep.M2
    unfold PT.Kf PT.KH; positivity
  unfold PT.Eb
  have : 0 < 36 * π.N ^ 2 * (1 + 4 * (Fintype.card (PPc π) : ℝ)) := by positivity
  have : 0 ≤ 192 * π.N * (π.nC + π.g.nA) * π.Kn M δ := by positivity
  have : 0 ≤ 96 * π.N * π.Kf M := by positivity
  have : 0 ≤ (π.N ^ 2 + 1) * Vs := by positivity
  nlinarith

/-- **The reversed order of the fillers is impossible.** -/
theorem not_rev (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2)
    (hEb : π.Eb M δ τ Vs ≤ κ / 4)
    (hL : ∀ i, |(C.t .fLow - π.vLR) i| ≤ τ * π.Kf M)
    (hR : ∀ i, |(C.t .fRight - π.vRR) i| ≤ τ * π.Kf M) : False := by
  have hN3 := hP.N3
  have hE := Err_num hC hP hτ hτ2 hs hτc π.volume_ZR' (π.fill_rev hP.N0) hL hR
  have hB := hP.cov.grid.boxy hP.β200
  have hGm : MeasurableSet π.boxR := PT.measurableSet_box _ _ _ _
  have hc := hP.card
  have hκ := hP.κ1
  obtain ⟨m, hm⟩ := hP.six
  have hNm : π.N = 12 * m + 6 := by rw [PT.N, hm]; push_cast; ring
  refine hB.not_frac (T := fun k => C.t (.cell k)) hGm hE (Eb_pos hP hτ) 0 (a := 0) (b := π.N)
    (L := 5 * π.N / 12) ?_ ?_ (by positivity) ?_
  · have : 2 * (2 * β) * (Fintype.card (Cell π.g.D) : ℝ) ≤ 1 / 30 := hc.2
    linarith
  · intro y hy s
    have e0 : Cham.pt 0 s y 0 = s := by simp [Cham.pt]
    have e1 : Cham.pt 0 s y 1 = y := by simp [Cham.pt]
    simp only [PT.boxR, mem_setOf_eq, mem_Icc, e0, e1]
    obtain ⟨h0, h1⟩ := hy
    constructor
    · rintro ⟨a1, a2, -, -⟩; exact ⟨a1, a2⟩
    · rintro ⟨a1, a2⟩; exact ⟨a1, a2, by linarith, h1⟩
  · intro n
    have h4 : 4 * π.Eb M δ τ Vs + 2 * β * (Fintype.card (Cell π.g.D) : ℝ) < 1 / 2 := by
      linarith [hc.1]
    refine lt_of_lt_of_le h4 ?_
    rw [hNm]
    rcases le_or_gt n (5 * m + 2) with hn | hn
    · have : (n : ℝ) ≤ 5 * m + 2 := by exact_mod_cast hn
      rw [abs_of_pos (by linarith)]; linarith
    · have : (5 * m + 3 : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_of_neg (by linarith)]; linarith

/-- The widths of the bottom row add up to the width of the grid. -/
theorem _root_.Hull.Per.PT.row_total {π : PT} {β : ℝ} (hG : GridOK π.g β) :
    ∑ k ∈ Finset.univ.filter (fun k : Cell π.g.D => (k 1 : ℕ) = 0),
      (π.g.hi k 0 - π.g.lo k 0) = π.g.D 0 := by
  have h1 : 0 < π.g.D 1 := by have := hG.H3; show 0 < π.g.H; omega
  rw [Finset.sum_nbij (fun k' : Cell π.g.D => (k' 0 : ℕ)) (t := Finset.range π.g.W)
    (g := fun s => π.g.X 0 (s + 1) - π.g.X 0 s)]
  · rw [Finset.sum_range_sub (fun s => π.g.X 0 s), hG.X0, hG.XW, sub_zero]; rfl
  · intro a _; exact Finset.mem_range.2 (a 0).isLt
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at ha hb
    exact cell_ext 0 (Fin.ext e) (Fin.ext (by rw [show (0 : Fin 2).rev = 1 from rfl, ha, hb]))
  · intro s hs
    have hs' := Finset.mem_range.1 hs
    refine ⟨mk2 (D := π.g.D) ⟨s, hs'⟩ ⟨0, h1⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq]
    rfl
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Tmpl.hi, Tmpl.lo, cons_val_zero, ha]

/-- **The rigidity of the grid.** Every cell is translated by at most `12 Eb`. -/
theorem grid_rigid (hC : C.OK r) (hP : π.Good β gm δ M wm κ Vs) {τ : ℝ} (hτ : 0 < τ)
    (hτ2 : τ ≤ 1 / 2) (hs : C.s ≤ τ ^ 2) (hτc : τ * π.Kc M δ ≤ wm / 2)
    (hτj : τ * π.Kc (M ^ 2 + 12 * M + 5) δ ≤ wm / 2)
    (hτH : τ * π.KH M ≤ 1 / 16) (hEb : π.Eb M δ τ Vs ≤ κ / 4) (hρ : τ * π.Kj M δ ≤ 1 / 10)
    (k : Cell π.g.D) (c : Fin 2) : |C.t (.cell k) c| ≤ 12 * π.Eb M δ τ Vs := by
  rcases fill_bnd hC hP hτ hτ2 hs hτH with hd | hr
  swap
  · exact (not_rev hC hP hτ hτ2 hs hτc hEb (fun i => (hr i).1) (fun i => (hr i).2)).elim
  have hN3 := hP.N3
  have hL : ∀ i, |(C.t .fLow - 0) i| ≤ τ * π.Kf M := fun i => by
    rw [sub_zero]; exact (hd i).1
  have hR : ∀ i, |(C.t .fRight - 0) i| ≤ τ * π.Kf M := fun i => by
    rw [sub_zero]; exact (hd i).2
  have hE := Err_num hC hP hτ hτ2 hs hτc π.volume_ZD (π.fill_disp hP.N0) hL hR
  have hB := hP.cov.grid.boxy hP.β200
  have hG := hP.cov.grid
  have hGm : MeasurableSet π.boxD := PT.measurableSet_box _ _ _ _
  have hc := hP.card
  have hκ := hP.κ1
  have hE0 := Eb_pos hP hτ
  have hβ0 := hP.β0
  have hβ := hP.β200
  have hWH : (π.g.W : ℝ) = π.g.H := by rw [hP.cov.sq]
  have hD : ∀ c, (π.g.D c : ℝ) = π.N := by
    intro c; fin_cases c
    · simp [Tmpl.D, PT.N]
    · simp [Tmpl.D, PT.N, hWH]
  refine hB.rigid (T := fun k => C.t (.cell k)) hGm hE hE0 (by linarith) hc.2 (by linarith [hc.1])
    ?_ (ρm := τ * π.Kj M δ) ?_ (by linarith [hc.1]) ?_ (by linarith [hc.1]) hG.line
    (PT.row_total hG) ?_ k c
  · intro c y s
    rw [hD, hD, PT.mem_boxD_iff _ c]
    have e1 : Cham.pt c s y c = s := by simp [Cham.pt]
    have e2 : Cham.pt c s y c.rev = y := by simp [Cham.pt, rev_ne]
    rw [e1, e2]
  · intro a b h0 h1 c'
    show |C.t (.cell a) c' - C.t (.cell b) c'| ≤ τ * π.Kj M δ
    have hb0 : (b 0 : ℕ) < π.g.W := (b 0).isLt
    have hb1 : (b 1 : ℕ) < π.g.H := (b 1).isLt
    have hJ : π.Jn (b 1) (b 0) := ⟨by omega, hb1, by omega, hb0⟩
    have := jn_bnd hC hP hτ hτ2 hs hτj hJ a b (by omega) (by omega) rfl rfl c'
    simpa only [Pi.sub_apply] using this
  · show π.g.W = π.g.H
    exact hP.cov.sq
  · intro a b ha hb hab h1
    have := hP.wid a b ha hb hab h1
    linarith

end Cfg

end

end Hull.Per
