import Cham.Tight
import Cham.Outline

/-!
# The chain in the hull

The points of the top chain, the corners of the walls and the corners of the base are points of
the convex hull of a placement; the chain increases in `x`. With `eq:wall` (`Cham/Outline`) the
area of the hull is at least `outA + (trapezoid sum of the chain) + (wall terms)`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ} {hW : WF S n} {τ : ℚ} {hs : Sm S τ τ} {hτ : 0 < τ} {δ : ℝ}

namespace Plc

/-- The convex hull of a placement. -/
noncomputable def hull (pl : Plc hW hs hτ δ) : Set P :=
  convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (pl.t k))

theorem mem_hull (pl : Plc hW hs hτ δ) {k : Pc (tmpl S n)} {a : (ℚ × ℚ) × ℕ}
    (ha : a ∈ (outV hW hs hτ k).L) {z : ℝ × ℝ}
    (hz : z = ((a.1.1 : ℝ) + pl.t k 0, (a.1.2 : ℝ) + pl.t k 1)) : InS pl.hull z := by
  subst hz
  apply subset_convexHull
  refine Set.mem_iUnion.2 ⟨k, ?_⟩
  show _ - pl.t k ∈ (outV hW hs hτ k).set
  have := (outV hW hs hτ k).mem_set ha
  convert this using 1
  ext i; fin_cases i <;> simp [qp]

theorem base_pts (pl : Plc hW hs hτ δ) :
    InS pl.hull (-7, 0) ∧ InS pl.hull (-7, -(Tb S n : ℝ)) ∧ InS pl.hull (apx (W S) (Tb S n)) ∧
      InS pl.hull ((W S : ℝ) + 7, -(Tb S n : ℝ)) ∧ InS pl.hull ((W S : ℝ) + 7, 0) := by
  have h0 : ∀ c, pl.t .base c = 0 := by intro c; rw [pl.base]; rfl
  have hL : (outV hW hs hτ .base).L = [((-7, -Tb S n), 0),
      (((W S : ℚ) / 2, -Tb S n - ((W S : ℚ) / 2 + 7) / 5), 2), (((W S : ℚ) + 7, -Tb S n), 3),
      (((W S : ℚ) + 7, 0), 5), ((-7, 0), 7)] := rfl
  refine ⟨pl.mem_hull (a := ((-7, 0), 7)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := ((-7, -Tb S n), 0)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := (((W S : ℚ) / 2, -Tb S n - ((W S : ℚ) / 2 + 7) / 5), 2)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := (((W S : ℚ) + 7, -Tb S n), 3)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := (((W S : ℚ) + 7, 0), 5)) (by rw [hL]; simp) ?_⟩ <;>
    simp only [h0, add_zero] <;> (try unfold apx) <;> push_cast <;> rfl

theorem wl_pts (pl : Plc hW hs hτ δ) :
    InS pl.hull (-7 + pl.t .wl 0, pl.t .wl 1) ∧
      InS pl.hull (-7 + pl.t .wl 0, (H n : ℝ) - 1 + pl.t .wl 1) ∧
      InS pl.hull (pl.t .wl 0, (H n : ℝ) + pl.t .wl 1) := by
  have hL : (outV hW hs hτ .wl).L =
      [((-7, 0), 1), ((0, 0), 3), ((0, (H n : ℚ)), 6), ((-7, (H n : ℚ) - 1), 7)] := rfl
  refine ⟨pl.mem_hull (a := ((-7, 0), 1)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := ((-7, (H n : ℚ) - 1), 7)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := ((0, (H n : ℚ)), 6)) (by rw [hL]; simp) ?_⟩ <;> push_cast <;> simp

theorem wr_pts (pl : Plc hW hs hτ δ) :
    InS pl.hull ((W S : ℝ) + 7 + pl.t .wr 0, pl.t .wr 1) ∧
      InS pl.hull ((W S : ℝ) + 7 + pl.t .wr 0, (H n : ℝ) - 1 + pl.t .wr 1) ∧
      InS pl.hull ((W S : ℝ) + pl.t .wr 0, (H n : ℝ) + pl.t .wr 1) := by
  have hL : (outV hW hs hτ .wr).L =
      [(((W S : ℚ), 0), 1), (((W S : ℚ) + 7, 0), 3), (((W S : ℚ) + 7, (H n : ℚ) - 1), 4),
        (((W S : ℚ), (H n : ℚ)), 7)] := rfl
  refine ⟨pl.mem_hull (a := (((W S : ℚ) + 7, 0), 3)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := (((W S : ℚ) + 7, (H n : ℚ) - 1), 4)) (by rw [hL]; simp) ?_,
    pl.mem_hull (a := (((W S : ℚ), (H n : ℚ)), 7)) (by rw [hL]; simp) ?_⟩ <;> push_cast <;> simp

/-- The roof tip of a column with a roof. -/
theorem roof_pt (pl : Plc hW hs hτ δ) {s : ℕ} (hsW : s < W S) (htop : top S s ≠ .plain) :
    InS pl.hull ((s : ℝ) + 1 / 2 + pl.t (.cell (cc s (H n - 1) hsW Hm1_lt)) 0,
      (H n : ℝ) + ((tipY S τ s : ℝ) + pl.t (.cell (cc s (H n - 1) hsW Hm1_lt)) 1)) := by
  have hroof : (cg S n τ τ true s (H n - 1)).roof = some ((s : ℚ) + 1 / 2, H n + tipY S τ s) := by
    unfold cg; dsimp only; rw [if_pos ⟨rfl, Hm1_add, htop⟩]
  have hmem : (((s : ℚ) + 1 / 2, (H n : ℚ) + tipY S τ s), 6) ∈
      (outV hW hs hτ (.cell (cc s (H n - 1) hsW Hm1_lt))).L := by
    show _ ∈ (cg S n τ τ true s (H n - 1)).verts
    unfold CellG.verts
    rw [hroof]
    simp
  refine pl.mem_hull hmem ?_
  push_cast; ring_nf

/-- The tip of a top piece. -/
theorem top_pt (pl : Plc hW hs hτ δ) {j : ℕ} (hj : j < nT S) :
    InS pl.hull (((tipT S τ j).1 : ℝ) + pl.t (.top ⟨j, hj⟩) 0,
      (H n : ℝ) + (((tipT S τ j).2 : ℝ) + pl.t (.top ⟨j, hj⟩) 1)) := by
  have hmem : (((tipT S τ j).1, (H n : ℚ) + (tipT S τ j).2), 6) ∈
      (outV hW hs hτ (.top ⟨j, hj⟩)).L := by
    have hL : (outV hW hs hτ (.top ⟨j, hj⟩)).L = Pc'.topList (Xq S n (H n - 1) (triSeam S j)) (H n)
        ((1 / 5 - τ) / gOf S j) τ (some ((tipT S τ j).1, H n + (tipT S τ j).2)) := rfl
    rw [hL]
    simp [Pc'.topList]
  refine pl.mem_hull hmem ?_
  push_cast; ring_nf

end Plc

/-! ## The chain increases -/

theorem incr_cons2 {p q : ℝ × ℝ} {l : List (ℝ × ℝ)} (h : p.1 < q.1) (hl : Incr (q :: l)) :
    Incr (p :: q :: l) :=
  List.isChain_cons_cons.2 ⟨h, hl⟩

namespace Ineqs

variable {I : Ineqs S n τ δ}

theorem rp_fst (s : ℕ) (hδ : δ ≤ 1 / 100) :
    (s : ℝ) + 1 / 2 - 1 / 100 ≤ (I.rp s).1 ∧ (I.rp s).1 ≤ (s : ℝ) + 1 / 2 + 1 / 100 := by
  have := abs_le.1 (I.sX s (H n - 1))
  unfold rp; constructor <;> dsimp only <;> linarith

theorem tp_fst {j k : ℕ} (hj : triSeam S j = k) (hδ : δ ≤ 1 / 100) :
    (k : ℝ) - 1 / 100 ≤ (I.tp j).1 ∧ (I.tp j).1 ≤ (k : ℝ) + 1 / 100 := by
  have := abs_le.1 (I.sxT j)
  have e : ((tipT S τ j).1 : ℝ) = k := by rw [tipT_fst, hj]; push_cast; ring
  unfold tp; rw [e]; constructor <;> dsimp only <;> linarith

theorem chn_incr (hδ : δ ≤ 1 / 100) : ∀ m j, j + m = nB S → ∀ e : ℝ × ℝ,
    ((12 * nB S : ℕ) : ℝ) + 3 / 4 ≤ e.1 → Incr (I.chn m j ++ [e]) := by
  intro m
  induction m with
  | zero =>
    intro j hj e he
    simp only [add_zero] at hj
    subst hj
    have := (I.rp_fst (12 * nB S) hδ).2
    exact incr_cons2 (by linarith) (List.isChain_singleton _)
  | succ m ih =>
    intro j hj e he
    have hjB : j < nB S := by omega
    obtain ⟨t, ht⟩ := I.chn_head m (j + 1)
    have hrest := ih (j + 1) (by omega) e he
    rw [ht] at hrest
    have hE := I.rp_fst (12 * (j + 1)) hδ
    have hO := I.rp_fst (12 * j) hδ
    push_cast at hE hO
    show Incr (I.rp (12 * j) :: (I.blk j ++ I.chn m (j + 1)) ++ [e])
    rw [ht, List.cons_append, List.append_assoc, List.cons_append]
    obtain ⟨b, hb⟩ := blocks_some hjB
    cases b with
    | lin l =>
      have hM := I.rp_fst (12 * j + 6) hδ
      push_cast at hM
      have : I.blk j = [I.rp (12 * j + 6)] := by unfold blk; rw [hb]
      rw [this]
      exact incr_cons2 (by linarith) (incr_cons2 (by linarith) hrest)
    | fB _ _ _ =>
      have hM := I.rp_fst (12 * j + 6) hδ
      push_cast at hM
      have : I.blk j = [I.rp (12 * j + 6)] := by unfold blk; rw [hb]
      rw [this]
      exact incr_cons2 (by linarith) (incr_cons2 (by linarith) hrest)
    | fP r t σ =>
      obtain ⟨h4, h8⟩ := triBlock_fP hb
      have hP := I.tp_fst h4 hδ
      have hQ := I.tp_fst h8 hδ
      push_cast at hP hQ
      unfold blk
      rw [hb]
      dsimp only
      split_ifs
      · exact incr_cons2 (by linarith) (incr_cons2 (by linarith) (incr_cons2 (by linarith) hrest))
      · exact incr_cons2 (by linarith) (incr_cons2 (by linarith) hrest)

/-- **The chain increases.** -/
theorem chain_incr (hδ : δ ≤ 1 / 100) :
    Incr ((I.l, I.eL) :: I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)]) := by
  have h := I.chn_incr hδ (nB S) 0 (by omega) ((W S : ℝ) + I.rr, I.eR) (by
    have := abs_le.1 I.sr
    have e : ((12 * nB S : ℕ) : ℝ) = (W S : ℝ) - 1 := by
      rw [show W S = 12 * nB S + 1 from rfl]; push_cast; ring
    rw [e]; dsimp only; linarith)
  obtain ⟨t, ht⟩ := I.chn_head (nB S) 0
  rw [ht] at h ⊢
  have := I.rp_fst (12 * 0) hδ
  have := abs_le.1 I.sl
  exact incr_cons2 (by simp only [mul_zero, Nat.cast_zero] at *; linarith) h

end Ineqs

/-! ## The nominal area is nonnegative -/

theorem trap_nonneg : ∀ l : List (ℝ × ℝ), Incr l → (∀ p ∈ l, 0 ≤ p.2) → 0 ≤ trap l
  | [], _, _ => le_rfl
  | [_], _, _ => le_rfl
  | p :: q :: l, h, hp => by
    rw [trap]
    have h1 := (List.isChain_cons_cons.1 h).1
    have h2 := trap_nonneg (q :: l) (List.isChain_cons_cons.1 h).2
      (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    have := hp p List.mem_cons_self
    have := hp q (List.mem_cons_of_mem _ List.mem_cons_self)
    have : 0 ≤ (q.1 - p.1) * (p.2 + q.2) := mul_nonneg (by linarith) (by linarith)
    linarith

theorem chn0_ok (hτ : 0 ≤ τ) : ∀ m j, j + m = nB S → ∀ e : ℝ × ℝ,
    ((12 * nB S : ℕ) : ℝ) + 1 / 2 < e.1 → 0 ≤ e.2 →
      Incr (chn0 S τ m j ++ [e]) ∧ ∀ p ∈ chn0 S τ m j ++ [e], 0 ≤ p.2 := by
  have hy : ∀ s, s < W S → 0 ≤ (rp0 S τ s).2 := by
    intro s hs; have := tipY_abs hτ hs
    unfold rp0; dsimp only
    have : 0 ≤ tipY S τ s := by
      unfold tipY
      have h1 : (s : ℚ) + 1 ≤ W S := by exact_mod_cast hs
      exact mul_nonneg (mul_nonneg hτ (by positivity)) (by linarith)
    exact_mod_cast this
  intro m
  induction m with
  | zero =>
    intro j hj e he he2
    simp only [add_zero] at hj
    subst hj
    refine ⟨incr_cons2 (by unfold rp0; dsimp only; push_cast at he ⊢; linarith)
      (List.isChain_singleton _), ?_⟩
    intro p hp
    simp only [chn0, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact hy _ (by unfold W; omega)
    · exact he2
  | succ m ih =>
    intro j hj e he he2
    have hjB : j < nB S := by omega
    obtain ⟨hi, hp⟩ := ih (j + 1) (by omega) e he he2
    obtain ⟨t, ht⟩ := chn0_head (S := S) (τ := τ) m (j + 1)
    rw [ht] at hi hp
    have hO := hy (12 * j) (by unfold W; omega)
    have e1 : chn0 S τ (m + 1) j ++ [e] =
        rp0 S τ (12 * j) :: (blk0 S τ j ++ rp0 S τ (12 * (j + 1)) :: (t ++ [e])) := by
      rw [chn0, ht]; simp
    rw [e1]
    obtain ⟨b, hb⟩ := blocks_some hjB
    have hxO : (rp0 S τ (12 * j)).1 = 12 * j + 1 / 2 := by unfold rp0; push_cast; ring
    have hxE : (rp0 S τ (12 * (j + 1))).1 = 12 * j + 25 / 2 := by unfold rp0; push_cast; ring
    rw [List.cons_append] at hi hp
    cases b with
    | fP r t' σ =>
      obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
      obtain ⟨-, h8⟩ := triBlock_fP hb
      have hb0 : blk0 S τ j = [tp0 S τ (j - S.lin.length + 1)] := by unfold blk0; rw [hb]
      have hx : (tp0 S τ (j - S.lin.length + 1)).1 = 12 * j + 8 := by
        unfold tp0; rw [tipT_fst, h8]; push_cast; ring
      have hyQ : 0 ≤ (tp0 S τ (j - S.lin.length + 1)).2 := by
        unfold tp0; dsimp only; exact_mod_cast (tipT_snd hτ hjt).1
      rw [hb0]
      refine ⟨incr_cons2 (by rw [hxO, hx]; linarith)
        (incr_cons2 (by rw [hx, hxE]; linarith) hi), ?_⟩
      · intro p hp'
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hp'
        rcases hp' with rfl | rfl | hp'
        · exact hO
        · exact hyQ
        · exact hp p (by simp only [List.mem_cons]; exact hp')
    | lin _ =>
      have hb0 : blk0 S τ j = [rp0 S τ (12 * j + 6)] := by unfold blk0; rw [hb]
      have hx : (rp0 S τ (12 * j + 6)).1 = 12 * j + 13 / 2 := by unfold rp0; push_cast; ring
      rw [hb0]
      refine ⟨incr_cons2 (by rw [hxO, hx]; linarith) (incr_cons2 (by rw [hx, hxE]; linarith) hi), ?_⟩
      intro p hp'
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hp'
      rcases hp' with rfl | rfl | hp'
      · exact hO
      · exact hy _ (by unfold W; have := blocks_lt hb; omega)
      · exact hp p (by simp only [List.mem_cons]; exact hp')
    | fB _ _ _ =>
      have hb0 : blk0 S τ j = [rp0 S τ (12 * j + 6)] := by unfold blk0; rw [hb]
      have hx : (rp0 S τ (12 * j + 6)).1 = 12 * j + 13 / 2 := by unfold rp0; push_cast; ring
      rw [hb0]
      refine ⟨incr_cons2 (by rw [hxO, hx]; linarith) (incr_cons2 (by rw [hx, hxE]; linarith) hi), ?_⟩
      intro p hp'
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hp'
      rcases hp' with rfl | rfl | hp'
      · exact hO
      · exact hy _ (by unfold W; have := blocks_lt hb; omega)
      · exact hp p (by simp only [List.mem_cons]; exact hp')

theorem I0_nonneg (hτ : 0 ≤ τ) : 0 ≤ I0 S τ := by
  obtain ⟨hi, hp⟩ := chn0_ok (S := S) hτ (nB S) 0 (by omega) ((W S : ℝ), 0)
    (by dsimp only; rw [show W S = 12 * nB S + 1 from rfl]; push_cast; linarith) le_rfl
  obtain ⟨t, ht⟩ := chn0_head (S := S) (τ := τ) (nB S) 0
  unfold I0
  rw [ht] at hi hp ⊢
  apply trap_nonneg
  · have := (rp0 S τ (12 * 0))
    refine incr_cons2 ?_ hi
    unfold rp0; simp
  · intro p hp'
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact le_rfl
    · exact hp p hp'

/-! ## Constants -/

theorem Tb_big : 16000 * ((nB S : ℚ) + 2) + 4 ≤ Tb S n := by
  unfold Tb
  have hW : (nB S : ℚ) + 1 ≤ W S := by
    rw [show W S = 12 * nB S + 1 from rfl]; push_cast
    have : (0 : ℚ) ≤ nB S := by positivity
    linarith
  have hH0 : (0 : ℚ) ≤ H n := by positivity
  have h0 : (0 : ℚ) ≤ nB S := by positivity
  have hx : (nB S : ℚ) + 2 ≤ (W S + 1) * (H n + 1) := by nlinarith
  generalize ((W S : ℚ) + 1) * (H n + 1) = x at hx ⊢
  have hx2 : x ≤ x ^ 2 := by nlinarith
  nlinarith

theorem alpha_small : alpha S * (4000 * ((nB S : ℚ) + 2)) ≤ 1 / 32 := by
  unfold alpha
  have hW : (W S : ℚ) = 12 * nB S + 1 := by rw [show W S = 12 * nB S + 1 from rfl]; push_cast; ring
  have h0 : (0 : ℚ) ≤ nB S := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by rw [hW]; positivity) (by norm_num), hW]
  nlinarith

theorem outA_nonneg : 0 ≤ outA (W S) (H n) (Tb S n) := by
  unfold outA
  have : (0 : ℝ) < Tb S n := by exact_mod_cast Tb_pos
  have : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have : (0 : ℝ) ≤ W S := by positivity
  have : (0 : ℝ) ≤ (W S : ℝ) * H n := by positivity
  nlinarith

/-! ## The chain points of a placement -/

namespace Plc

variable (pl : Plc hW hs hτ δ) (hδ0 : 0 ≤ δ) (hδ : 6 * δ < 1 / 2000)
  (hδp : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S → 120 * δ < par S n (rkL S r s))
  (hδa : ∀ i, i < n → 2400 * δ < aL S n i ∧ 2400 * δ < aR S n i)

theorem rp_mem {s : ℕ} (hsW : s < W S) (htop : top S s ≠ .plain) :
    InS pl.hull (((pl.ineqs hδ0 hδ hδp hδa).rp s).1,
      (H n : ℝ) + ((pl.ineqs hδ0 hδ hδp hδa).rp s).2) := by
  have := pl.roof_pt hsW htop
  show InS pl.hull ((s : ℝ) + 1 / 2 + pl.cX 0 s (H n - 1),
    (H n : ℝ) + ((tipY S τ s : ℝ) + pl.cX 1 s (H n - 1)))
  rw [pl.cX_eq 0 hsW Hm1_lt, pl.cX_eq 1 hsW Hm1_lt]
  exact this

theorem tp_mem {j : ℕ} (hj : j < nT S) :
    InS pl.hull (((pl.ineqs hδ0 hδ hδp hδa).tp j).1,
      (H n : ℝ) + ((pl.ineqs hδ0 hδ hδp hδa).tp j).2) := by
  have := pl.top_pt hj
  show InS pl.hull (((tipT S τ j).1 : ℝ) + pl.tX 0 j, (H n : ℝ) + (((tipT S τ j).2 : ℝ) + pl.tX 1 j))
  have e : ∀ c, pl.tX c j = pl.t (.top ⟨j, hj⟩) c := fun c => by unfold tX; rw [dif_pos hj]
  rw [e, e]
  exact this

theorem top_post (j : ℕ) : top S (12 * j) ≠ .plain := by
  unfold top; rw [if_pos (by omega)]; exact nofun

theorem top_out {j : ℕ} {b : Blk} (hb : (blocks S)[j]? = some b) (hnP : ∀ r t σ, b ≠ .fP r t σ) :
    top S (12 * j + 6) ≠ .plain := by
  unfold top
  rw [if_neg (by omega), show (12 * j + 6) / 12 = j by omega, hb]
  cases b with
  | lin _ => dsimp only; rw [if_pos (by omega)]; exact nofun
  | fB _ _ _ => dsimp only; rw [if_pos (by omega)]; exact nofun
  | fP r t σ => exact absurd rfl (hnP r t σ)

theorem chain_mem : ∀ m j, j + m = nB S → ∀ z ∈ (pl.ineqs hδ0 hδ hδp hδa).chn m j,
    InS pl.hull (z.1, (H n : ℝ) + z.2) := by
  intro m
  induction m with
  | zero =>
    intro j hj z hz
    simp only [Ineqs.chn, List.mem_singleton] at hz
    subst hz
    exact pl.rp_mem hδ0 hδ hδp hδa (by unfold W; omega) (top_post j)
  | succ m ih =>
    intro j hj z hz
    have hjB : j < nB S := by omega
    simp only [Ineqs.chn, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | hz
    · exact pl.rp_mem hδ0 hδ hδp hδa (by unfold W; omega) (top_post j)
    · obtain ⟨b, hb⟩ := blocks_some hjB
      unfold Ineqs.blk at hz
      rw [hb] at hz
      cases b with
      | lin l =>
        simp only [List.mem_singleton] at hz; subst hz
        exact pl.rp_mem hδ0 hδ hδp hδa (by unfold W; omega) (top_out hb (by intro r t σ; simp))
      | fB r t σ =>
        simp only [List.mem_singleton] at hz; subst hz
        exact pl.rp_mem hδ0 hδ hδp hδa (by unfold W; omega) (top_out hb (by intro r t σ; simp))
      | fP r t σ =>
        obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
        dsimp only at hz
        split_ifs at hz
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact pl.tp_mem hδ0 hδ hδp hδa (by omega)
          · exact pl.tp_mem hδ0 hδ hδp hδa hjt
        · simp only [List.mem_singleton] at hz; subst hz
          exact pl.tp_mem hδ0 hδ hδp hδa hjt
    · exact ih (j + 1) (by omega) z hz

/-- **The area of the hull of a placement** is at least the outline with the top chain. -/
theorem area_ge (hδ1 : δ ≤ 1 / 100) (I : Ineqs S n τ δ) (hI : I = pl.ineqs hδ0 hδ hδp hδa) :
    ENNReal.ofReal (outA (W S) (H n) (Tb S n) +
        trap ((I.l, I.eL) :: I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)]) +
        ((H n : ℝ) + 1) * (I.rr - I.l) / 2 + (Tb S n : ℝ) / 2 * (max (-I.l) 0 + max I.rr 0)) ≤
      MeasureTheory.volume pl.hull := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := pl.base_pts
  obtain ⟨w1, w2, w3⟩ := pl.wl_pts
  obtain ⟨v1, v2, v3⟩ := pl.wr_pts
  have hl0 : I.l = pl.t .wl 0 := by rw [hI]; rfl
  have he0 : I.eL = pl.t .wl 1 := by rw [hI]; rfl
  have hr0 : I.rr = pl.t .wr 0 := by rw [hI]; rfl
  have hf0 : I.eR = pl.t .wr 1 := by rw [hI]; rfl
  rw [← hl0, ← he0] at w1 w2 w3
  rw [← hr0, ← hf0] at v1 v2 v3
  have hin := I.chain_incr hδ1
  set inner := (I.chn (nB S) 0).map (fun p => (p.1, (H n : ℝ) + p.2)) with hinner
  have hlist : (I.l, (H n : ℝ) + I.eL) :: inner ++ [((W S : ℝ) + I.rr, (H n : ℝ) + I.eR)] =
      ((I.l, I.eL) :: (I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)])).map
        (fun p => (p.1, p.2 + (H n : ℝ))) := by
    simp only [hinner, List.map_cons, List.map_append, List.map_nil, List.cons_append, add_comm]
  have hinA : Incr ((I.l, (H n : ℝ) + I.eL) :: inner ++ [((W S : ℝ) + I.rr, (H n : ℝ) + I.eR)]) := by
    rw [hlist]
    exact (List.isChain_map _).2 (by rw [← List.cons_append]; exact hin)
  have hmi : ∀ z ∈ inner, InS pl.hull z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    rw [hI] at hp
    exact pl.chain_mem hδ0 hδ hδp hδa (nB S) 0 (by omega) p hp
  have hl : |I.l| ≤ 1 := by have := I.sl; linarith
  have hr : |I.rr| ≤ 1 := by have := I.sr; linarith
  have hW4 : (4 : ℝ) ≤ W S := by
    have := W_ge hW; exact_mod_cast (show 4 ≤ W S by omega)
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  have key := outline (S := pl.hull) (convex_convexHull ℝ _) b1 b2 b3 b4 b5 w1 w2 w3 v1 v2 v3
    inner hinA hmi hl hr I.eL0 I.eR0 hW4 hH1
  rw [hlist, trap_lift] at key
  have hlast : lastX ((I.l, I.eL) :: (I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)])) =
      (W S : ℝ) + I.rr := by
    rw [← List.cons_append, lastX_split _ [] _]; rfl
  rw [hlast] at key
  convert key using 2
  rw [List.cons_append]
  ring

/-- **Soundness of a placement**: if the hull of a placement has area at most `outA + I0`, the
signal system holds at `ε = τ²` with the signals read from the first column. -/
theorem sound (hδ1 : δ ≤ 1 / 100) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (harea : MeasureTheory.volume pl.hull ≤ ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ)) :
    S.Holds ((τ : ℝ) ^ 2) (pl.ineqs hδ0 hδ hδp hδa).u := by
  set I := pl.ineqs hδ0 hδ hδp hδa with hI
  have key := (pl.area_ge hδ0 hδ hδp hδa hδ1 I hI).trans harea
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg outA_nonneg (I0_nonneg hs.τ0))] at key
  have hT : 16000 * ((nB S : ℝ) + 2) + 4 ≤ (Tb S n : ℝ) := by exact_mod_cast Tb_big (S := S) (n := n)
  have hα : (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) ≤ 1 / 32 := by
    have := (Rat.cast_le (K := ℝ)).2 (alpha_small (S := S)); push_cast at this; linarith
  obtain ⟨hB, he⟩ := I.tight hW hs hδ1 hh hT hα (by linarith)
  exact I.holds hW hs hδ1 hh hB he

end Plc

end Hull.Cham.Lay