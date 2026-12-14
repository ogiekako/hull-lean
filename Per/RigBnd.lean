import Per.RigGlue

/-!
# Template bounds for the rigidity estimates

Crude bounds, polynomial in the side `N`, that turn the abstract estimates of the rigidity argument
into numbers: the pocket lies in the box `[-3N, 3N]²` (`volume_pocket_le`), a template piece has
area at most `144 N²` once placed (`volume_L0_le`), the grid pieces and the fillers lie in the box
(`abs_le_of_mem`), the obstacle rows are at most `Rb` (`sum_obs_le`, `sum_obsH_le`), and two
translates of a convex set in the box differ by area at most `24 N` times the shift
(`vol_tr_le`).
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal symmDiff

noncomputable section

namespace PT

variable {π : PT} {β gm δ : ℝ}

/-- **The pocket has area at most `36 N²`.** -/
theorem volume_pocket_le (hN : 0 ≤ π.N) :
    volume (HSet π.pocket) ≤ ENNReal.ofReal (36 * π.N ^ 2) := by
  refine (measure_mono (π.pocket_sub_ball hN)).trans (le_of_eq ?_)
  rw [Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin]
  congr 1
  ring

/-- A point of the box `[0, N]²` is in the pocket. -/
theorem mem_pocket_of_sq {y : P} (h0 : 0 ≤ y 0) (h0' : y 0 ≤ π.N) (h1' : y 1 ≤ π.N)
    (h1 : 0 ≤ y 1) : y ∈ HSet π.pocket := by
  rw [mem_pocket]; exact ⟨h0, h1', by linarith⟩

/-- A point of the pocket is in the box `[-3N, 3N]²`. -/
theorem abs_le_of_pocket (hN : 0 ≤ π.N) {y : P} (hy : y ∈ HSet π.pocket) (i : Fin 2) :
    |y i| ≤ 3 * π.N := by
  have := π.pocket_sub_ball hN hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)] at this
  have := this i
  rwa [Real.norm_eq_abs] at this

/-- A full cell lies in the square of the grid. -/
theorem full_sq (h : π.CoverOK β) (k : Cell π.g.D) {y : P} (hy : y ∈ π.fullS k) :
    0 ≤ y 0 ∧ y 0 ≤ π.N ∧ 0 ≤ y 1 ∧ y 1 ≤ π.N := by
  have hG := h.grid
  rw [fullS, Tmpl.mem_full] at hy
  obtain ⟨a1, a2, a3, a4, -, -⟩ := hy
  have hk0 : (k 0 : ℕ) < π.g.W := (k 0).isLt
  have hk1 : (k 1 : ℕ) < π.g.H := (k 1).isLt
  have x0 : 0 ≤ π.g.X (k 1) (k 0) := by
    rw [← hG.X0 (k 1)]; exact hG.X_le (Nat.zero_le _) hk0.le
  have x1 := hG.X_leW (r := k 1) (s := (k 0 : ℕ) + 1) (by omega)
  have y0 := hG.Y_nonneg (r := k 1) (s := k 0) hk1.le
  have y1 := hG.Y_leH (r := (k 1 : ℕ) + 1) (s := k 0) (by omega)
  have hNH : π.N = π.g.H := by rw [N, h.sq]
  refine ⟨by linarith, by rw [N]; linarith, by linarith, by rw [hNH]; linarith⟩

/-- A cut triangle lies near the top of the grid. -/
theorem triL_box (h : π.CoverOK β) (hK : π.CutOK gm δ) (c : Fin π.nC) {y : P}
    (hy : y ∈ HSet (π.triL c)) : |y 0| ≤ 3 * π.N ∧ |y 1| ≤ 3 * π.N := by
  have hG := h.grid
  rw [mem_triL] at hy
  obtain ⟨t1, t2, t3⟩ := hy
  obtain ⟨d0, d1⟩ := dL_le hG hK c
  have hgap := π.XT_gap hG (s := π.cc c) (by have := hK.cc2 c; omega)
    (by have := hK.ccW c; omega)
  obtain ⟨g0, g1⟩ := hK.gL c
  obtain ⟨f0, f1⟩ := hK.fL c
  have hgpos : 0 < π.gL c := by linarith [hK.δ0, hK.δg]
  have hdL : π.dL c = π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1)) := rfl
  have hX0 : 0 ≤ π.XT (π.cc c - 1) := by
    rw [XT, ← hG.X0 (π.g.H - 1)]; exact hG.X_le (Nat.zero_le _) (by have := hK.ccW c; omega)
  have hX1 : π.XT (π.cc c) ≤ π.N := hG.X_leW (by have := hK.ccW c; omega)
  have hNH : π.N = π.H := by rw [N, H, h.sq]
  have hH3 : (3 : ℝ) ≤ π.N := by
    rw [N]; exact_mod_cast (show 3 ≤ π.g.W from h.sq ▸ h.grid.H3)
  have hx1 : y 0 - π.XT (π.cc c - 1) ≤ π.XT (π.cc c) - π.XT (π.cc c - 1) := by
    by_contra hc
    push Not at hc
    have : π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1)) <
        π.gL c * (y 0 - π.XT (π.cc c - 1)) := mul_lt_mul_of_pos_left hc hgpos
    linarith
  have hx0 : -2 ≤ y 0 - π.XT (π.cc c - 1) := by
    by_contra hc
    push Not at hc
    have : π.fL c * 2 < π.fL c * -(y 0 - π.XT (π.cc c - 1)) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  have hy0 : π.H - 1 ≤ y 1 := by
    have : 0 ≤ π.gL c * (π.XT (π.cc c) - π.XT (π.cc c - 1) - (y 0 - π.XT (π.cc c - 1))) :=
      mul_nonneg hgpos.le (by linarith)
    nlinarith
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A cut triangle lies near the top of the grid. -/
theorem triR_box (h : π.CoverOK β) (hK : π.CutOK gm δ) (c : Fin π.nC) {y : P}
    (hy : y ∈ HSet (π.triR c)) : |y 0| ≤ 3 * π.N ∧ |y 1| ≤ 3 * π.N := by
  have hG := h.grid
  rw [mem_triR] at hy
  obtain ⟨t1, t2, t3⟩ := hy
  obtain ⟨d0, d1⟩ := dR_le hG hK c
  have hgap := π.XT_gap hG (s := π.cc c + 1) (by omega) (by have := hK.ccW c; omega)
  simp only [Nat.add_sub_cancel] at hgap
  obtain ⟨g0, g1⟩ := hK.gR c
  obtain ⟨f0, f1⟩ := hK.fR c
  have hgpos : 0 < π.gR c := by linarith [hK.δ0, hK.δg]
  have hdR : π.dR c = π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c)) := rfl
  have hX0 : 0 ≤ π.XT (π.cc c) := by
    rw [XT, ← hG.X0 (π.g.H - 1)]; exact hG.X_le (Nat.zero_le _) (by have := hK.ccW c; omega)
  have hX1 : π.XT (π.cc c + 1) ≤ π.N := hG.X_leW (by have := hK.ccW c; omega)
  have hNH : π.N = π.H := by rw [N, H, h.sq]
  have hH3 : (3 : ℝ) ≤ π.N := by
    rw [N]; exact_mod_cast (show 3 ≤ π.g.W from h.sq ▸ h.grid.H3)
  have hx1 : -(π.XT (π.cc c + 1) - π.XT (π.cc c)) ≤ y 0 - π.XT (π.cc c + 1) := by
    by_contra hc
    push Not at hc
    have : π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c)) <
        π.gR c * -(y 0 - π.XT (π.cc c + 1)) := mul_lt_mul_of_pos_left (by linarith) hgpos
    linarith
  have hx0 : y 0 - π.XT (π.cc c + 1) ≤ 2 := by
    by_contra hc
    push Not at hc
    have : π.fR c * 2 < π.fR c * (y 0 - π.XT (π.cc c + 1)) :=
      mul_lt_mul_of_pos_left hc (by linarith)
    linarith
  have hy0 : π.H - 1 ≤ y 1 := by
    have : 0 ≤ π.gR c * (π.XT (π.cc c + 1) - π.XT (π.cc c) + (y 0 - π.XT (π.cc c + 1))) :=
      mul_nonneg hgpos.le (by linarith)
    nlinarith
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem ancL_pocket (h : π.CoverOK β) {M δa : ℝ} (hAn : π.AncOK M δa) (a : Fin π.g.nA) {y : P}
    (hy : y ∈ HSet (π.g.ancL a)) : y ∈ HSet π.pocket := by
  rw [Tmpl.mem_ancL] at hy
  obtain ⟨h0, h1, h2⟩ := hy
  obtain ⟨a0, -, a5⟩ := hAn.aL a
  have hδ := hAn.δ0
  have hY := abs_le.1 (h.grid.nearY (π.g.ar a) 0 (by have := hAn.arH a; omega))
  have hr1 : (1 : ℝ) ≤ π.g.ar a := by exact_mod_cast hAn.ar1 a
  have hrH : (π.g.ar a : ℝ) + 2 ≤ π.g.H := by exact_mod_cast hAn.arH a
  have hβ := h.grid.β_lt
  have hN : π.N = (π.g.H : ℝ) := by simp only [N, h.sq]
  set Y := π.g.Y (π.g.ar a) 0
  set α := π.g.aL a
  have hlo : α * (Y - 1 / 5) ≤ α * y 1 := by linarith
  have hhi : α * y 1 ≤ α * (Y + 1 / 5) := by linarith
  have e1 := le_of_mul_le_mul_left hlo (by linarith)
  have e2 := le_of_mul_le_mul_left hhi (by linarith)
  have e3 : y 0 ≤ α / 5 := by linarith
  exact mem_pocket_of_sq h0 (by linarith) (by linarith) (by linarith)

theorem ancR_pocket (h : π.CoverOK β) {M δa : ℝ} (hAn : π.AncOK M δa) (a : Fin π.g.nA) {y : P}
    (hy : y ∈ HSet (π.g.ancR a)) : y ∈ HSet π.pocket := by
  rw [Tmpl.mem_ancR] at hy
  obtain ⟨h0, h1, h2⟩ := hy
  obtain ⟨a0, -, a5⟩ := hAn.aR a
  have hδ := hAn.δ0
  have hY := abs_le.1 (h.grid.nearY (π.g.ar a) (π.g.W - 1) (by have := hAn.arH a; omega))
  have hr1 : (1 : ℝ) ≤ π.g.ar a := by exact_mod_cast hAn.ar1 a
  have hrH : (π.g.ar a : ℝ) + 2 ≤ π.g.H := by exact_mod_cast hAn.arH a
  have hβ := h.grid.β_lt
  have hN : π.N = (π.g.H : ℝ) := by simp only [N, h.sq]
  have hW : π.N = (π.g.W : ℝ) := rfl
  set Y := π.g.Y (π.g.ar a) (π.g.W - 1)
  set α := π.g.aR a
  have hlo : α * (Y - 1 / 5) ≤ α * y 1 := by linarith
  have hhi : α * y 1 ≤ α * (Y + 1 / 5) := by linarith
  have e1 := le_of_mul_le_mul_left hlo (by linarith)
  have e2 := le_of_mul_le_mul_left hhi (by linarith)
  have e3 : (π.g.W : ℝ) - α / 5 ≤ y 0 := by linarith
  have hN3 : (2 : ℝ) ≤ π.g.W := by exact_mod_cast h.grid.W2
  exact mem_pocket_of_sq (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The grid pieces, the anchors and the fillers lie in the box `[-3N, 3N]²`.** -/
theorem abs_le_of_mem (h : π.CoverOK β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    {j : PPc π}
    (hj : j.isSmall = false) {y : P} (hy : y ∈ HSet (π.L0 j)) (i : Fin 2) :
    |y i| ≤ 3 * π.N := by
  have hN : 0 ≤ π.N := by rw [N]; positivity
  cases j with
  | fLow =>
    refine abs_le_of_pocket hN ?_ i
    rw [L0, mem_fLow] at hy
    rw [mem_pocket]; exact ⟨hy.1, by linarith [hy.2.1], hy.2.2⟩
  | fRight =>
    refine abs_le_of_pocket hN ?_ i
    rw [L0, mem_fRight] at hy
    rw [mem_pocket]; exact ⟨by linarith [hy.1], hy.2.1, hy.2.2⟩
  | cell k =>
    have := full_sq h k (Tmpl.mem_cell.1 (mem_cell.1 hy).1).1
    exact abs_le_of_pocket hN (mem_pocket_of_sq this.1 this.2.1 this.2.2.2 this.2.2.1) i
  | ancL a => exact abs_le_of_pocket hN (ancL_pocket h hAn a hy) i
  | ancR a => exact abs_le_of_pocket hN (ancR_pocket h hAn a hy) i
  | plug _ _ => simp [PPc.isSmall] at hj
  | triL c =>
    have := triL_box h hK c hy
    fin_cases i
    · exact this.1
    · exact this.2
  | triR c =>
    have := triR_box h hK c hy
    fin_cases i
    · exact this.1
    · exact this.2

/-- The bound on the numbers of obstacle rows. -/
def Rb (π : PT) : ℝ := ∑ j, (((π.L0 j).length : ℝ) + 1) + 3

end PT

namespace Cfg

variable {π : PT} {C : Cfg π} {r : ℝ}

theorem length_V (j : PPc π) : (C.V j).length = (π.L0 j).length := by
  simp [V, RRep.shrink, RRep.shift]

theorem sum_obs_le (S : PPc π) : ∑ k, ((C.obs S k).length : ℝ) ≤ π.Rb := by
  rw [Fintype.sum_sum_type, PT.Rb]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · simp only [obs]
    split_ifs
    · simp
    · rw [length_V]; linarith
  · simp [Fin.sum_univ_three, obs, PT.ext]; norm_num

theorem sum_obsH_le : ∑ k, ((C.obsH k).length : ℝ) ≤ π.Rb := by
  rw [Fintype.sum_sum_type, PT.Rb]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
  · simp only [obsH]; rw [length_V]; linarith
  · simp [Fin.sum_univ_two, obsH, PT.extH]; norm_num

/-- **The area of a placed template piece.** -/
theorem volume_L0_le (hC : C.OK r) (hs : C.s ≤ 1 / 2) (hN : 0 ≤ π.N) (j : PPc π) :
    volume (HSet (π.L0 j)) ≤ ENNReal.ofReal (144 * π.N ^ 2) := by
  have h1 := (measure_mono (hC.inside j)).trans (PT.volume_pocket_le hN)
  rw [C.volume_V hC.s1] at h1
  have hs0 := hC.s0
  have hq : (1 / 4 : ℝ) ≤ (1 - C.s) ^ 2 := by nlinarith
  calc volume (HSet (π.L0 j))
      = ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 4) * volume (HSet (π.L0 j))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal ((1 - C.s) ^ 2) * volume (HSet (π.L0 j))) := by
        gcongr
    _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (36 * π.N ^ 2) := by gcongr
    _ = ENNReal.ofReal (144 * π.N ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf

end Cfg

/-- **Two translates of a convex set in a box.** -/
theorem vol_tr_le {X : Set P} (hX : Convex ℝ X) (hXm : MeasurableSet X) {B : ℝ}
    (hb : ∀ x ∈ X, ∀ i, |x i| ≤ B) (hB : 0 ≤ B) (v1 v2 : P) :
    volume (tr X v1 ∆ tr X v2) ≤
      ENNReal.ofReal (8 * B * (|(v2 - v1) 0| + |(v2 - v1) 1|)) := by
  refine (vol_symmDiff_tr hX hXm (lo := fun _ => -B) (hi := fun _ => B)
    (fun x hx i => abs_le.1 (hb x hx i)) (fun _ => by linarith) v1 v2).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

end

end Hull.Per
