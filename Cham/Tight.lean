import Cham.Chain

/-!
# The budget is tight

If the chain above `H` with the wall terms of the outline (`eq:wall`) does not exceed the nominal
area `I0`, then `B = 0` and every block has zero excess; then every linear test holds at `ε = τ²`
and every `F`-test holds: the signal system has the solution `u`.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ} {τ : ℚ} {δ : ℝ}

theorem blocks_of_lin {l : LinT} (h : l ∈ S.lin) : ∃ j : ℕ, (blocks S)[j]? = some (Blk.lin l) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  refine ⟨i, ?_⟩
  rw [blocks_getElem?, if_pos hi, List.getElem?_eq_getElem hi, e]
  rfl

theorem blocks_of_fs {r t : ℕ} (h : (r, t) ∈ S.fs) :
    ∃ j : ℕ, (blocks S)[j]? = some (.fP r t true) ∧ (blocks S)[j + 2]? = some (.fP r t false) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
  refine ⟨S.lin.length + 4 * i, ?_, ?_⟩
  · rw [blocks_getElem?, if_neg (by omega),
      show (S.lin.length + 4 * i - S.lin.length) / 4 = i by omega, List.getElem?_eq_getElem hi, e,
      show (S.lin.length + 4 * i - S.lin.length) % 4 = 0 by omega]
    rfl
  · rw [blocks_getElem?, if_neg (by omega),
      show (S.lin.length + 4 * i + 2 - S.lin.length) / 4 = i by omega, List.getElem?_eq_getElem hi,
      e, show (S.lin.length + 4 * i + 2 - S.lin.length) % 4 = 2 by omega]
    rfl

theorem nB_pos (hW : WF S n) : 0 < nB S := by
  have : 1 ≤ S.lin.length := List.length_pos_iff.2 hW.lin_ne
  unfold nB blocks; simp; omega

theorem max_sum_ge {l r : ℝ} (h : l ≤ r) : |l| + |r| ≤ 2 * (max (-l) 0 + max r 0) := by
  rcases le_total 0 l with hl | hl <;> rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hl, abs_of_nonneg hr, max_eq_right (by linarith), max_eq_left hr]; linarith
  · rw [abs_of_nonneg hl, abs_of_nonpos hr, max_eq_right (by linarith), max_eq_right hr]; linarith
  · rw [abs_of_nonpos hl, abs_of_nonneg hr, max_eq_left (by linarith), max_eq_left hr]; linarith
  · rw [abs_of_nonpos hl, abs_of_nonpos hr, max_eq_left (by linarith), max_eq_right hr]; linarith

namespace Ineqs

variable {I : Ineqs S n τ δ}

theorem trap_cons2 (p q : ℝ × ℝ) (t : List (ℝ × ℝ)) (e : ℝ × ℝ) :
    trap ((p :: q :: t) ++ [e]) = trap [p, q] + trap ((q :: t) ++ [e]) := by
  simp only [List.cons_append]; rw [trap, trap2]

/-- **The whole chain** against the nominal area. -/
theorem chain_total (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {k : ℕ} (hk : k < nB S) :
    I0 S τ + I.Z / 16 + I.exc k - 4000 * ((nB S : ℝ) + 2) * I.B ≤
      trap ((I.l, I.eL) :: I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)]) := by
  have hc := I.chain_ge hW hs hδ hh hk (nB S) 0 (by omega)
  have hbal : I.balT 0 = 0 := by
    unfold balT
    rcases h : (blocks S)[0]? with _ | b
    · rfl
    cases b with
    | fB r t σ => exact absurd (blocks_fB_prev h).1 (by omega)
    | lin _ => rfl
    | fP _ _ _ => rfl
  rw [hbal, if_pos (Nat.zero_le _)] at hc
  have hB0 := B_nonneg (I := I) hW
  have hB4 := B_le (I := I) hW
  obtain ⟨t, ht⟩ := I.chn_head (nB S) 0
  obtain ⟨t0, ht0⟩ := chn0_head (S := S) (τ := τ) (nB S) 0
  unfold I0
  rw [ht, ht0, trap_cons2, trap_cons2]
  rw [ht, ht0] at hc
  have s0 : 12 * 0 < W S := by unfold W; omega
  have key := trap2_ge (o1 := 0) (o2 := 0) (a1 := I.l) (a2 := I.eL)
    (e1 := ((12 * 0 : ℕ) : ℝ) + 1 / 2) (e2 := (tipY S τ (12 * 0) : ℝ))
    (c1 := I.X (12 * 0) (H n - 1)) (c2 := I.Y (12 * 0) (H n - 1))
    (h := (τ : ℝ) * (W S : ℝ) ^ 2) (K := 2 * I.B)
    (by push_cast; linarith)
    (by have := B_ge_U (I := I) hW; unfold U at this; have := abs_nonneg I.rr; linarith)
    (X_top hW s0) (by linarith) I.eL0 (η_post hW hs s0)
    (by rw [abs_zero]; exact mul_nonneg (by exact_mod_cast hs.τ0) (by positivity))
    (tipY_abs hs.τ0 s0)
  simp only [zero_add] at key
  have m1 : (τ : ℝ) * (W S : ℝ) ^ 2 * (2 * I.B) ≤ 1 / 100 * (2 * I.B) :=
    mul_le_mul_of_nonneg_right hh (by linarith)
  have hp := η_post (I := I) hW hs s0
  have e0 := I.eL0
  unfold Ineqs.rp rp0 at *
  unfold Ineqs.η at hc hp
  unfold Z
  simp only [Nat.mul_zero] at *
  push_cast at *
  linarith

/-- **Tightness.** -/
theorem tight (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {T : ℝ} (hT : 16000 * ((nB S : ℝ) + 2) + 4 ≤ T)
    (hα : (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) ≤ 1 / 32)
    (hv : trap ((I.l, I.eL) :: I.chn (nB S) 0 ++ [((W S : ℝ) + I.rr, I.eR)]) +
        ((H n : ℝ) + 1) * (I.rr - I.l) / 2 + T / 2 * (max (-I.l) 0 + max I.rr 0) ≤ I0 S τ) :
    I.B = 0 ∧ ∀ k, k < nB S → I.exc k = 0 := by
  have hlr : I.l ≤ I.rr := by
    have a := I.wl 0 H_pos (by unfold paired; omega)
    have b := I.row_mono (Nat.zero_le (W S - 1)) Wm1_lt (H_pos (n := n))
    have c := I.wr 0 H_pos (by unfold paired; omega)
    linarith
  have hms := max_sum_ge hlr
  have hU0 := U_nonneg (I := I)
  have hZ0 := Z_nonneg (I := I) hW
  have hH : (0 : ℝ) ≤ ((H n : ℝ) + 1) * (I.rr - I.l) / 2 := by
    have : (0 : ℝ) ≤ (H n : ℝ) + 1 := by positivity
    have := mul_nonneg this (sub_nonneg.2 hlr); linarith
  have hT0 : 0 ≤ T := by have : (0 : ℝ) ≤ nB S := by positivity
                         linarith
  have p1 : T / 2 * (I.U / 2) ≤ T / 2 * (max (-I.l) 0 + max I.rr 0) :=
    mul_le_mul_of_nonneg_left (by unfold U; linarith) (by linarith)
  have p2 : (4000 * ((nB S : ℝ) + 2) + 1) * I.U ≤ T / 4 * I.U :=
    mul_le_mul_of_nonneg_right (by linarith) hU0
  have p3 : (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) * I.Z ≤ 1 / 32 * I.Z :=
    mul_le_mul_of_nonneg_right hα hZ0
  have eB : 4000 * ((nB S : ℝ) + 2) * I.B =
      4000 * ((nB S : ℝ) + 2) * I.U + (alpha S : ℝ) * (4000 * ((nB S : ℝ) + 2)) * I.Z := by
    unfold B; ring
  have key : ∀ k, k < nB S → I.U + I.Z / 32 + I.exc k ≤ 0 := by
    intro k hk
    have := I.chain_total hW hs hδ hh hk
    linarith
  obtain ⟨hU, hZ⟩ : I.U = 0 ∧ I.Z = 0 := by
    have := key 0 (nB_pos hW)
    have := exc_nonneg (I := I) hW hs hh 0
    constructor <;> linarith
  refine ⟨by unfold B; rw [hU, hZ]; ring, fun k hk => ?_⟩
  have := key k hk
  have := exc_nonneg (I := I) hW hs hh k
  linarith

/-- A linear test with zero excess holds. -/
theorem lin_test {k : ℕ} {l : LinT} (hb : (blocks S)[k]? = some (.lin l)) (he : I.exc k = 0) :
    l.val ((τ : ℝ) ^ 2) I.u ≤ 0 := by
  unfold exc at he
  rw [hb] at he
  dsimp only at he
  have := le_max_right 0 (l.val ((τ : ℝ) ^ 2) I.u)
  linarith

/-- **The triangle of the supported tips.** At the supported positions the triangle `O P* Q*`
has the sign of `-σ F(r, t)`. -/
theorem crs_nom {k r t : ℕ} {σ : Bool} (hb : (blocks S)[k]? = some (.fP r t σ)) (ur ut : ℝ) :
    crs (rp0 S τ (12 * k))
        (((tipT S τ (k - S.lin.length)).1 : ℝ) + kk * ur,
          ((tipT S τ (k - S.lin.length)).2 : ℝ) + kk * ur * (-(sgn σ : ℝ) * dd + sCo S k * τ))
        (((tipT S τ (k - S.lin.length + 1)).1 : ℝ) + kk * ut,
          ((tipT S τ (k - S.lin.length + 1)).2 : ℝ) + kk * ut * ((sgn σ : ℝ) * DD + sCo S k * τ)) =
      -(sgn σ : ℝ) * (11025 / 176) * F ur ut := by
  obtain ⟨h1, -, h3, -, -⟩ := blocks_fP hb
  have t1 : triBlock S (k - S.lin.length) = k := by unfold triBlock; omega
  have t2 : triBlock S (k - S.lin.length + 1) = k := by unfold triBlock; omega
  unfold tipT
  rw [if_pos h3, if_neg (by omega), t1, t2]
  unfold crs rp0 tipY fq post dd DD kk sCo F
  push_cast
  ring

/-- Raising `p` inside the cone of slopes `±g` over `s` raises the triangle over a flat chord. -/
theorem crs_mono {o1 o2 p1 p2 s1 s2 q1 q2 g : ℝ} (hP : g * |p1 - s1| ≤ p2 - s2) (hg : 1 ≤ g)
    (hA : 7 ≤ q1 - o1) (hB : |q2 - o2| ≤ 1) :
    crs (o1, o2) (s1, s2) (q1, q2) ≤ crs (o1, o2) (p1, p2) (q1, q2) := by
  unfold crs
  dsimp only
  have c1 : (q1 - o1) * (g * |p1 - s1|) ≤ (q1 - o1) * (p2 - s2) :=
    mul_le_mul_of_nonneg_left hP (by linarith)
  have c2 : 7 * 1 * |p1 - s1| ≤ (q1 - o1) * g * |p1 - s1| :=
    mul_le_mul_of_nonneg_right (mul_le_mul hA hg (by norm_num) (by linarith)) (abs_nonneg _)
  have c3 : (q2 - o2) * (p1 - s1) ≤ |q2 - o2| * |p1 - s1| := by
    rw [← abs_mul]; exact le_abs_self _
  have c4 : |q2 - o2| * |p1 - s1| ≤ 1 * |p1 - s1| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have e : (q1 - o1) * (p2 - o2) - (q2 - o2) * (p1 - o1) -
      ((q1 - o1) * (s2 - o2) - (q2 - o2) * (s1 - o1)) =
      (q1 - o1) * (p2 - s2) - (q2 - o2) * (p1 - s1) := by ring
  have := abs_nonneg (p1 - s1)
  nlinarith

/-- At `B = 0` a `P`-block with zero excess has its post at the nominal place, `Q` at its
support point, and `P` not above the chord. -/
theorem fP_zero (hW : WF S n) (hs : Sm S τ τ) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (hB : I.B = 0) {k r t : ℕ} {σ : Bool} (hb : (blocks S)[k]? = some (.fP r t σ))
    (he : I.exc k = 0) :
    I.xT (k - S.lin.length + 1) = kk * I.u t ∧
      I.yT (k - S.lin.length + 1) = kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ) ∧
      I.η (12 * k) = 0 ∧
      crs (I.rp (12 * k)) (I.tp (k - S.lin.length)) (I.tp (k - S.lin.length + 1)) ≤ 0 := by
  unfold exc at he
  rw [hb] at he
  dsimp only at he
  have hq := supQ (I := I) hW hs hb
  rw [hB] at hq he
  have hk := blocks_lt hb
  have sO : 12 * k < W S := by unfold W; omega
  have hb1 := bS_abs hs.τ0 hh sO
  have g1 : (1 : ℝ) < gOf S (k - S.lin.length + 1) := by exact_mod_cast gOf_gt (S := S) _
  have hη := η_post (I := I) hW hs sO
  have hm := le_max_left 0 (crs (I.rp (12 * k)) (I.tp (k - S.lin.length))
    (I.tp (k - S.lin.length + 1)) / 2)
  have hm' := le_max_right 0 (crs (I.rp (12 * k)) (I.tp (k - S.lin.length))
    (I.tp (k - S.lin.length + 1)) / 2)
  generalize max 0 (crs (I.rp (12 * k)) (I.tp (k - S.lin.length))
    (I.tp (k - S.lin.length + 1)) / 2) = M at hm hm' he
  generalize hx : I.xT (k - S.lin.length + 1) - kk * I.u t = x at hq he
  generalize (gOf S (k - S.lin.length + 1) : ℝ) = g at hq g1
  have a1 : bS S τ k * x ≤ |x| := by
    have : bS S τ k * x ≤ |bS S τ k| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have : |bS S τ k| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
    linarith
  have a2 : 1 * |x| ≤ g * |x| := mul_le_mul_of_nonneg_right g1.le (abs_nonneg _)
  have hx0 : |x| = 0 := by
    by_contra hne
    have : 0 < (g - 1) * |x| := mul_pos (by linarith) (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
    nlinarith
  have hx' : x = 0 := abs_eq_zero.1 hx0
  subst hx'
  simp only [abs_zero, mul_zero, sub_zero] at hq he
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The chord from the post to `Q` is flat and long. -/
theorem chord_bd (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {k r t : ℕ} {σ : Bool}
    (hb : (blocks S)[k]? = some (.fP r t σ)) :
    7 ≤ ((tipT S τ (k - S.lin.length + 1)).1 : ℝ) + kk * I.u t - (rp0 S τ (12 * k)).1 ∧
      |((tipT S τ (k - S.lin.length + 1)).2 : ℝ) + kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ) -
        (rp0 S τ (12 * k)).2| ≤ 1 := by
  have hk := blocks_lt hb
  obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
  obtain ⟨-, h8⟩ := triBlock_fP hb
  have sO : 12 * k < W S := by unfold W; omega
  have hu : |I.u t| ≤ δ := I.sX _ _
  have hut := abs_le.1 hu
  have hkk : (kk : ℝ) = 105 / 44 := by unfold kk; push_cast; ring
  have hq1 : ((tipT S τ (k - S.lin.length + 1)).1 : ℝ) = 12 * k + 8 := by
    rw [tipT_fst, h8]; push_cast; ring
  constructor
  · rw [hq1, hkk]; unfold rp0; push_cast; linarith
  have hsg : |(sgn σ : ℝ)| = 1 := by cases σ <;> simp [sgn]
  have hsC' : |(sCo S k : ℝ)| ≤ (W S : ℝ) + 9 := by exact_mod_cast sCo_abs (S := S) k sO
  have hτ0 : (0 : ℝ) ≤ τ := by exact_mod_cast hs.τ0
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hτW : (τ : ℝ) * W S ≤ 1 / 100 := by
    have : (τ : ℝ) * W S ≤ τ * (W S) ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hW1
    linarith
  have hfac : |(sgn σ : ℝ) * DD + sCo S k * τ| ≤ 8 := by
    have e1 : |(sgn σ : ℝ) * DD| = 15 / 2 := by
      rw [abs_mul, hsg]; unfold DD; push_cast; norm_num
    have e2 : |(sCo S k : ℝ) * τ| ≤ ((W S : ℝ) + 9) * τ := by
      rw [abs_mul, abs_of_nonneg hτ0]; exact mul_le_mul_of_nonneg_right hsC' hτ0
    have e3 : ((W S : ℝ) + 9) * τ ≤ 1 / 10 := by nlinarith
    have := abs_add_le ((sgn σ : ℝ) * DD) ((sCo S k : ℝ) * τ)
    linarith
  have hqy : |(kk : ℝ) * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, hkk, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 44)]
    have : |I.u t| * |(sgn σ : ℝ) * DD + sCo S k * τ| ≤ (1 / 100) * 8 :=
      mul_le_mul (by linarith) hfac (abs_nonneg _) (by norm_num)
    nlinarith
  have a := abs_le.1 (tipT_abs hs.τ0 hjt)
  have b := abs_le.1 (tipY_abs hs.τ0 sO)
  have c := abs_le.1 hqy
  unfold rp0
  rw [abs_le]
  constructor <;> dsimp only <;> linarith

/-- **An `F`-test with zero excess** holds with the sign `σ`. -/
theorem fP_test (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hB : I.B = 0) {k r t : ℕ} {σ : Bool}
    (hb : (blocks S)[k]? = some (.fP r t σ)) (he : I.exc k = 0) :
    0 ≤ (sgn σ : ℝ) * F (I.u r) (I.u t) := by
  obtain ⟨hxQ, hyQ, hηz, hcrs⟩ := fP_zero (I := I) hW hs hh hB hb he
  have hk := blocks_lt hb
  have sO : 12 * k < W S := by unfold W; omega
  have hX0 : I.X (12 * k) (H n - 1) = 0 := by
    have := X_top (I := I) hW sO; rw [hB] at this; exact abs_nonpos_iff.1 (by linarith)
  have hO : I.rp (12 * k) = rp0 S τ (12 * k) := by
    unfold Ineqs.rp rp0; unfold Ineqs.η at hηz; rw [hX0, hηz, add_zero, add_zero]
  have hQ : I.tp (k - S.lin.length + 1) =
      (((tipT S τ (k - S.lin.length + 1)).1 : ℝ) + kk * I.u t,
        ((tipT S τ (k - S.lin.length + 1)).2 : ℝ) + kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ)) := by
    unfold Ineqs.tp; rw [hxQ, hyQ]
  rw [hO, hQ] at hcrs
  have hp := supP (I := I) hW hs hb
  rw [hB] at hp
  obtain ⟨hA, hB2⟩ := chord_bd (I := I) hs hδ hh hb
  have g1P : (1 : ℝ) < gOf S (k - S.lin.length) := by exact_mod_cast gOf_gt (S := S) _
  have hmono := crs_mono (o1 := (rp0 S τ (12 * k)).1) (o2 := (rp0 S τ (12 * k)).2)
    (p1 := ((tipT S τ (k - S.lin.length)).1 : ℝ) + I.xT (k - S.lin.length))
    (p2 := ((tipT S τ (k - S.lin.length)).2 : ℝ) + I.yT (k - S.lin.length))
    (s1 := ((tipT S τ (k - S.lin.length)).1 : ℝ) + kk * I.u r)
    (s2 := ((tipT S τ (k - S.lin.length)).2 : ℝ) +
      kk * I.u r * (-(sgn σ : ℝ) * dd + sCo S k * τ))
    (g := (gOf S (k - S.lin.length) : ℝ))
    (by rw [show ((tipT S τ (k - S.lin.length)).1 : ℝ) + I.xT (k - S.lin.length) -
          (((tipT S τ (k - S.lin.length)).1 : ℝ) + kk * I.u r) = I.xT (k - S.lin.length) - kk * I.u r
          by ring]
        linarith)
    g1P.le hA hB2
  have hnom := crs_nom (τ := τ) hb (I.u r) (I.u t)
  have e : crs (rp0 S τ (12 * k)) (I.tp (k - S.lin.length))
      (((tipT S τ (k - S.lin.length + 1)).1 : ℝ) + kk * I.u t,
        ((tipT S τ (k - S.lin.length + 1)).2 : ℝ) + kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ)) =
      crs ((rp0 S τ (12 * k)).1, (rp0 S τ (12 * k)).2)
        (((tipT S τ (k - S.lin.length)).1 : ℝ) + I.xT (k - S.lin.length),
          ((tipT S τ (k - S.lin.length)).2 : ℝ) + I.yT (k - S.lin.length))
        (((tipT S τ (k - S.lin.length + 1)).1 : ℝ) + kk * I.u t,
          ((tipT S τ (k - S.lin.length + 1)).2 : ℝ) + kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ)) :=
    rfl
  rw [e] at hcrs
  have : -(sgn σ : ℝ) * (11025 / 176) * F (I.u r) (I.u t) ≤ 0 := by
    rw [← hnom]; exact hmono.trans hcrs
  linarith

/-- **The signal system holds.** -/
theorem holds (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) (hB : I.B = 0)
    (he : ∀ k, k < nB S → I.exc k = 0) : S.Holds ((τ : ℝ) ^ 2) I.u := by
  refine ⟨fun l hl => ?_, fun p hp => ?_⟩
  · obtain ⟨j, hj⟩ := blocks_of_lin hl
    exact lin_test hj (he j (blocks_lt hj))
  · obtain ⟨j, h1, h2⟩ := blocks_of_fs (r := p.1) (t := p.2) hp
    have a := fP_test (I := I) hW hs hδ hh hB h1 (he j (blocks_lt h1))
    have b := fP_test (I := I) hW hs hδ hh hB h2 (he (j + 2) (blocks_lt h2))
    simp only [sgn, if_true, Bool.false_eq_true, if_false] at a b
    push_cast at a b
    linarith

end Ineqs

end Hull.Cham.Lay
