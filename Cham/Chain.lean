import Cham.PathVals
import Cham.ChainAlg

/-!
# The top chain

The chain of the convex hull above height `H` (heights relative to `H`): the corner of the left
wall, the roof tips of the posts and of the outputs, the tips of the top pieces (`Q` always, `P`
when it is above the chord), and the corner of the right wall. Its trapezoid sum splits into one
term per block; each block is compared with the nominal one.
-/

namespace Hull.Cham.Lay

open Sig

variable {S : Sys} {n : ℕ} {τ : ℚ} {δ : ℝ}

/-! ## Blocks in sequence -/

theorem blocks_fB_prev {j r t : ℕ} {σ : Bool} (h : (blocks S)[j]? = some (.fB r t σ)) :
    1 ≤ j ∧ (blocks S)[j - 1]? = some (.fP r t σ) := by
  rw [blocks_getElem?] at h
  split_ifs at h with hj
  · obtain ⟨l', _, e⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨f, hf1, hf⟩ := Option.bind_eq_some_iff.1 h
    have : (j - S.lin.length) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : (j - S.lin.length) % 4 <;> simp at hf
    · obtain ⟨rfl, rfl, rfl⟩ := hf
      refine ⟨by omega, ?_⟩
      rw [blocks_getElem?, if_neg (by omega), show (j - 1 - S.lin.length) / 4 = (j - S.lin.length) / 4 by
        omega, hf1, show (j - 1 - S.lin.length) % 4 = 0 by omega]
      rfl
    · obtain ⟨rfl, rfl, rfl⟩ := hf
      refine ⟨by omega, ?_⟩
      rw [blocks_getElem?, if_neg (by omega), show (j - 1 - S.lin.length) / 4 = (j - S.lin.length) / 4 by
        omega, hf1, show (j - 1 - S.lin.length) % 4 = 2 by omega]
      rfl

theorem blocks_fP_succ {j r t : ℕ} {σ : Bool} (h : (blocks S)[j]? = some (.fP r t σ)) :
    (blocks S)[j + 1]? = some (.fB r t σ) := by
  rw [blocks_getElem?] at h ⊢
  split_ifs at h with hj
  · obtain ⟨l', _, e⟩ := Option.map_eq_some_iff.1 h
    cases e
  · obtain ⟨f, hf1, hf⟩ := Option.bind_eq_some_iff.1 h
    have : (j - S.lin.length) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [if_neg (by omega)]
    interval_cases hm : (j - S.lin.length) % 4 <;> simp at hf
    · obtain ⟨rfl, rfl, rfl⟩ := hf
      rw [show (j + 1 - S.lin.length) / 4 = (j - S.lin.length) / 4 by omega, hf1,
        show (j + 1 - S.lin.length) % 4 = 1 by omega]; rfl
    · obtain ⟨rfl, rfl, rfl⟩ := hf
      rw [show (j + 1 - S.lin.length) / 4 = (j - S.lin.length) / 4 by omega, hf1,
        show (j + 1 - S.lin.length) % 4 = 3 by omega]; rfl

theorem blocks_some {j : ℕ} (hj : j < nB S) : ∃ b, (blocks S)[j]? = some b :=
  ⟨_, List.getElem?_eq_getElem hj⟩

theorem blocks_nB : (blocks S)[nB S]? = none := List.getElem?_eq_none (le_refl _)

theorem triBlock_fP {j r t : ℕ} {σ : Bool} (h : (blocks S)[j]? = some (.fP r t σ)) :
    triSeam S (j - S.lin.length) = 12 * j + 4 ∧ triSeam S (j - S.lin.length + 1) = 12 * j + 8 := by
  obtain ⟨h1, -, h3, -, -⟩ := blocks_fP h
  unfold triSeam triBlock
  constructor
  · rw [if_pos h3]; congr 2; omega
  · rw [if_neg (by omega)]; congr 2; omega

/-! ## Nominal points -/

noncomputable section

/-- The nominal roof tip of column `s`, relative to height `H`. -/
def rp0 (S : Sys) (τ : ℚ) (s : ℕ) : ℝ × ℝ := ((s : ℝ) + 1 / 2, (tipY S τ s : ℝ))

/-- The nominal tip of the top piece `jt`, relative to height `H`. -/
def tp0 (S : Sys) (τ : ℚ) (jt : ℕ) : ℝ × ℝ := (((tipT S τ jt).1 : ℝ), ((tipT S τ jt).2 : ℝ))

/-- The nominal points of block `j` between its posts. -/
def blk0 (S : Sys) (τ : ℚ) (j : ℕ) : List (ℝ × ℝ) :=
  match (blocks S)[j]? with
  | some (.fP _ _ _) => [tp0 S τ (j - S.lin.length + 1)]
  | some _ => [rp0 S τ (12 * j + 6)]
  | none => []

/-- The nominal chain from the post of block `j` over `m` blocks. -/
def chn0 (S : Sys) (τ : ℚ) : ℕ → ℕ → List (ℝ × ℝ)
  | 0, j => [rp0 S τ (12 * j)]
  | m + 1, j => rp0 S τ (12 * j) :: (blk0 S τ j ++ chn0 S τ m (j + 1))

/-- **The nominal area above `H`.** -/
noncomputable def I0 (S : Sys) (τ : ℚ) : ℝ :=
  trap ((0, 0) :: chn0 S τ (nB S) 0 ++ [((W S : ℝ), 0)])

theorem chn0_head (m j : ℕ) : ∃ t, chn0 S τ m j = rp0 S τ (12 * j) :: t := by
  cases m <;> exact ⟨_, rfl⟩

theorem trap_split' (a : List (ℝ × ℝ)) (p q : ℝ × ℝ) (t : List (ℝ × ℝ)) (e : ℝ × ℝ) :
    trap ((p :: (a ++ q :: t)) ++ [e]) = trap (p :: a ++ [q]) + trap ((q :: t) ++ [e]) := by
  have := trap_split q (t ++ [e]) (p :: a)
  simp only [List.cons_append, List.append_assoc] at this ⊢
  exact this

theorem trap_chn0 (m j : ℕ) (e : ℝ × ℝ) :
    trap (chn0 S τ (m + 1) j ++ [e]) =
      trap (rp0 S τ (12 * j) :: blk0 S τ j ++ [rp0 S τ (12 * (j + 1))]) +
        trap (chn0 S τ m (j + 1) ++ [e]) := by
  obtain ⟨t, ht⟩ := chn0_head (S := S) (τ := τ) m (j + 1)
  rw [chn0, ht]
  exact trap_split' _ _ _ _ _

/-! ## The actual points -/

namespace Ineqs

variable (I : Ineqs S n τ δ)

/-- The lift of the roof tip of column `s`. -/
def η (s : ℕ) : ℝ := I.Y s (H n - 1)

/-- The roof tip of column `s`, relative to height `H`. -/
def rp (s : ℕ) : ℝ × ℝ :=
  ((s : ℝ) + 1 / 2 + I.X s (H n - 1), (tipY S τ s : ℝ) + I.Y s (H n - 1))

/-- The tip of the top piece `jt`, relative to height `H`. -/
def tp (jt : ℕ) : ℝ × ℝ := (((tipT S τ jt).1 : ℝ) + I.xT jt, ((tipT S τ jt).2 : ℝ) + I.yT jt)

/-- Whether the chain takes the tip `P` of the `P`-block `j`: when it is above the chord. -/
def takeP (j : ℕ) : Prop :=
  0 ≤ crs (I.rp (12 * j)) (I.tp (j - S.lin.length)) (I.tp (j - S.lin.length + 1))

open Classical in
/-- The points of block `j` between its posts. -/
noncomputable def blk (j : ℕ) : List (ℝ × ℝ) :=
  match (blocks S)[j]? with
  | some (.fP _ _ _) =>
    if I.takeP j then [I.tp (j - S.lin.length), I.tp (j - S.lin.length + 1)]
    else [I.tp (j - S.lin.length + 1)]
  | some _ => [I.rp (12 * j + 6)]
  | none => []

/-- The chain from the post of block `j` over `m` blocks. -/
noncomputable def chn : ℕ → ℕ → List (ℝ × ℝ)
  | 0, j => [I.rp (12 * j)]
  | m + 1, j => I.rp (12 * j) :: (I.blk j ++ chn m (j + 1))

theorem chn_head (m j : ℕ) : ∃ t, I.chn m j = I.rp (12 * j) :: t := by
  cases m <;> exact ⟨_, rfl⟩

theorem trap_chn (m j : ℕ) (e : ℝ × ℝ) :
    trap (I.chn (m + 1) j ++ [e]) =
      trap (I.rp (12 * j) :: I.blk j ++ [I.rp (12 * (j + 1))]) + trap (I.chn m (j + 1) ++ [e]) := by
  obtain ⟨t, ht⟩ := I.chn_head m (j + 1)
  rw [chn, ht]
  exact trap_split' _ _ _ _ _

end Ineqs

/-! ## Bounds -/

theorem tipY_abs (hτ : 0 ≤ τ) {s : ℕ} (hs : s < W S) :
    |(tipY S τ s : ℝ)| ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by
  have h1 : (s : ℚ) + 1 ≤ W S := by exact_mod_cast hs
  have h0 : (0 : ℚ) ≤ s := by positivity
  have a : 0 ≤ tipY S τ s := by
    unfold tipY; exact mul_nonneg (mul_nonneg hτ (by linarith)) (by linarith)
  have b : tipY S τ s ≤ τ * (W S) ^ 2 := by
    unfold tipY
    have : ((s : ℚ) + 1 / 2) * (W S - s - 1 / 2) ≤ (W S) ^ 2 := by nlinarith
    calc τ * (s + 1 / 2) * (W S - s - 1 / 2) = τ * ((s + 1 / 2) * (W S - s - 1 / 2)) := by ring
      _ ≤ τ * (W S) ^ 2 := mul_le_mul_of_nonneg_left this hτ
  have a' : (0 : ℝ) ≤ tipY S τ s := by exact_mod_cast a
  have b' : (tipY S τ s : ℝ) ≤ τ * (W S) ^ 2 := by exact_mod_cast b
  rw [abs_le]; constructor <;> linarith

theorem tipT_abs (hτ : 0 ≤ τ) {jt : ℕ} (hj : jt < nT S) :
    |((tipT S τ jt).2 : ℝ)| ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := tipT_snd hτ hj
  have a' : (0 : ℝ) ≤ (tipT S τ jt).2 := by exact_mod_cast a
  have b' : ((tipT S τ jt).2 : ℝ) ≤ τ * (W S) ^ 2 := by exact_mod_cast b
  rw [abs_le]; constructor <;> linarith

/-- The slope of the chord between two posts: `(f(o) - f(e)) / 2 = -6 b`. -/
theorem tipY_post_diff (j : ℕ) :
    ((tipY S τ (12 * j) : ℝ) - tipY S τ (12 * (j + 1))) / 2 =
      -6 * ((τ : ℝ) * ((W S : ℝ) - 24 * j - 13)) := by
  unfold tipY; push_cast; ring

namespace Ineqs

variable {I : Ineqs S n τ δ}

theorem B_nonneg (hW : WF S n) : 0 ≤ I.B := U_nonneg.trans (B_ge_U hW)

theorem B_le (hW : WF S n) : I.B ≤ 4 * δ := by
  have hW1 : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hα : (alpha S : ℝ) ≤ 1 := by
    have : alpha S ≤ 1 := by
      unfold alpha; rw [div_le_one (by positivity)]; linarith
    exact_mod_cast this
  have hZ := Z_nonneg (I := I) hW
  have hZ2 : I.Z ≤ 2 * δ := by
    unfold Z
    have := abs_le.1 (I.sY 0 (H n - 1)); have := abs_le.1 (I.sY (W S - 1) (H n - 1)); linarith
  have : (alpha S : ℝ) * I.Z ≤ 1 * I.Z := mul_le_mul_of_nonneg_right hα hZ
  have := I.sl; have := I.sr
  unfold B U; linarith

theorem X_top (hW : WF S n) {s : ℕ} (hs : s < W S) : |I.X s (H n - 1)| ≤ 2 * I.B := by
  have := read (I := I) hW hs Hm1_lt
  rwa [xs_un (by unfold paired H; omega), sub_zero] at this

theorem η_ge (hW : WF S n) (hs : Sm S τ τ) {s : ℕ} (hsW : s < W S) :
    Vp S n τ I.u (H n - 1) s - I.pe s ≤ I.η s :=
  path (I := I) hW hs Hm1_lt hsW

theorem pe_eq (s : ℕ) : I.pe s = ((s % 12 : ℕ) : ℝ) * (76 * I.B) := rfl

theorem η_post (hW : WF S n) (hs : Sm S τ τ) {j : ℕ} (hj : 12 * j < W S) : 0 ≤ I.η (12 * j) := by
  have h1 := η_ge (I := I) hW hs hj
  have h2 := Vp_nonneg (S := S) (n := n) (τ := τ) (u := I.u)
    (fl_post hW (show (12 * j) % 12 = 0 by omega)) (H n - 1)
  rw [pe_eq, show (12 * j) % 12 = 0 by omega] at h1
  simp only [Nat.cast_zero, zero_mul, sub_zero] at h1
  linarith

theorem η_lin (hW : WF S n) (hs : Sm S τ τ) {j : ℕ} {l : LinT}
    (hb : (blocks S)[j]? = some (.lin l)) :
    max 0 (l.val ((τ : ℝ) ^ 2) I.u) - 456 * I.B ≤ I.η (12 * j + 6) := by
  have hj := blocks_lt hb
  have h1 := η_ge (I := I) hW hs (show 12 * j + 6 < W S by unfold W; omega)
  rw [pe_eq, show (12 * j + 6) % 12 = 6 by omega] at h1
  have h2 := Vp_lin (u := I.u) (τ := τ) hW hb
  have h3 := Vp_nonneg (S := S) (n := n) (τ := τ) (u := I.u) (fl_lin_out hW hb) (H n - 1)
  push_cast at h1
  have : max 0 (l.val ((τ : ℝ) ^ 2) I.u) ≤ Vp S n τ I.u (H n - 1) (12 * j + 6) := max_le h3 h2
  linarith

/-- The value of a balance block. -/
def bal (I : Ineqs S n τ δ) (t : ℕ) (σ : Bool) : ℝ :=
  -((kk : ℝ) * I.u t * ((sgn σ : ℝ) * DD + 9 / 2 * τ))

theorem η_bal (hW : WF S n) (hs : Sm S τ τ) {j r t : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fB r t σ)) :
    I.bal t σ - 456 * I.B ≤ I.η (12 * j + 6) := by
  have hj := blocks_lt hb
  have h1 := η_ge (I := I) hW hs (show 12 * j + 6 < W S by unfold W; omega)
  rw [pe_eq, show (12 * j + 6) % 12 = 6 by omega] at h1
  have h2 := Vp_B (u := I.u) (τ := τ) hW hb
  push_cast at h1
  unfold bal
  linarith

/-- **The support of `Q`.** -/
theorem supQ (hW : WF S n) (hs : Sm S τ τ) {j r t : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fP r t σ)) :
    (kk : ℝ) * I.u t * ((sgn σ : ℝ) * DD + sCo S j * τ) +
        (gOf S (j - S.lin.length + 1) : ℝ) * |I.xT (j - S.lin.length + 1) - kk * I.u t| -
        612 * I.B ≤ I.yT (j - S.lin.length + 1) := by
  obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
  obtain ⟨-, h8⟩ := triBlock_fP hb
  have hj := blocks_lt hb
  have hB := B_nonneg (I := I) hW
  generalize hjt' : j - S.lin.length + 1 = jt at *
  have tl := I.topl jt hjt
  have tr := I.topr jt hjt
  rw [h8, show 12 * j + 8 - 1 = 12 * j + 7 by omega] at tl
  rw [h8] at tr
  have x7 := abs_le.1 (X_top (I := I) hW (show 12 * j + 7 < W S by unfold W; omega))
  have x8 := abs_le.1 (X_top (I := I) hW (show 12 * j + 8 < W S by unfold W; omega))
  have y7 := η_ge (I := I) hW hs (show 12 * j + 7 < W S by unfold W; omega)
  have y8 := η_ge (I := I) hW hs (show 12 * j + 8 < W S by unfold W; omega)
  rw [pe_eq, show (12 * j + 7) % 12 = 7 by omega] at y7
  rw [pe_eq, show (12 * j + 8) % 12 = 8 by omega] at y8
  obtain ⟨v1, v2⟩ := Vp_Q (u := I.u) (τ := τ) hW hb
  rw [hjt'] at v1 v2
  unfold η at y7 y8
  push_cast at y7 y8
  have g1 : (1 : ℝ) < gOf S jt := by exact_mod_cast gOf_gt (S := S) jt
  have g2 : (gOf S jt : ℝ) < 6 / 5 := by
    have := gOf_lt hjt; have := (Rat.cast_lt (K := ℝ)).2 this; push_cast at this; exact this
  generalize (gOf S jt : ℝ) = g at *
  have m1 : g * (-(2 * I.B)) ≤ g * I.X (12 * j + 7) (H n - 1) :=
    mul_le_mul_of_nonneg_left x7.1 (by linarith)
  have m2 : g * I.X (12 * j + 8) (H n - 1) ≤ g * (2 * I.B) :=
    mul_le_mul_of_nonneg_left x8.2 (by linarith)
  have m3 : g * I.B ≤ 6 / 5 * I.B := mul_le_mul_of_nonneg_right g2.le hB
  rcases abs_cases (I.xT jt - kk * I.u t) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

/-- **The support of `P`.** -/
theorem supP (hW : WF S n) (hs : Sm S τ τ) {j r t : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fP r t σ)) :
    (kk : ℝ) * I.u r * (-(sgn σ : ℝ) * dd + sCo S j * τ) +
        (gOf S (j - S.lin.length) : ℝ) * |I.xT (j - S.lin.length) - kk * I.u r| -
        612 * I.B ≤ I.yT (j - S.lin.length) := by
  obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
  obtain ⟨h4, -⟩ := triBlock_fP hb
  have hj := blocks_lt hb
  have hB := B_nonneg (I := I) hW
  have hjt0 : j - S.lin.length < nT S := by omega
  generalize hjt' : j - S.lin.length = jt at *
  have tl := I.topl jt hjt0
  have tr := I.topr jt hjt0
  rw [h4, show 12 * j + 4 - 1 = 12 * j + 3 by omega] at tl
  rw [h4] at tr
  have x3 := abs_le.1 (X_top (I := I) hW (show 12 * j + 3 < W S by unfold W; omega))
  have x4 := abs_le.1 (X_top (I := I) hW (show 12 * j + 4 < W S by unfold W; omega))
  have y3 := η_ge (I := I) hW hs (show 12 * j + 3 < W S by unfold W; omega)
  have y4 := η_ge (I := I) hW hs (show 12 * j + 4 < W S by unfold W; omega)
  rw [pe_eq, show (12 * j + 3) % 12 = 3 by omega] at y3
  rw [pe_eq, show (12 * j + 4) % 12 = 4 by omega] at y4
  obtain ⟨v1, v2⟩ := Vp_P (u := I.u) (τ := τ) hW hb
  rw [hjt'] at v1 v2
  unfold η at y3 y4
  push_cast at y3 y4
  have g1 : (1 : ℝ) < gOf S jt := by exact_mod_cast gOf_gt (S := S) jt
  have g2 : (gOf S jt : ℝ) < 6 / 5 := by
    have := gOf_lt hjt0; have := (Rat.cast_lt (K := ℝ)).2 this; push_cast at this; exact this
  generalize (gOf S jt : ℝ) = g at *
  have m1 : g * (-(2 * I.B)) ≤ g * I.X (12 * j + 3) (H n - 1) :=
    mul_le_mul_of_nonneg_left x3.1 (by linarith)
  have m2 : g * I.X (12 * j + 4) (H n - 1) ≤ g * (2 * I.B) :=
    mul_le_mul_of_nonneg_left x4.2 (by linarith)
  have m3 : g * I.B ≤ 6 / 5 * I.B := mul_le_mul_of_nonneg_right g2.le hB
  rcases abs_cases (I.xT jt - kk * I.u r) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

/-! ## Blocks against the nominal chain -/

/-- The slope `b` of the chord over the posts of block `j`. -/
def bS (S : Sys) (τ : ℚ) (j : ℕ) : ℝ := (τ : ℝ) * ((W S : ℝ) - 24 * j - 13)

theorem bS_abs (hτ : 0 ≤ τ) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {j : ℕ} (hj : 12 * j < W S) :
    |bS S τ j| ≤ 1 := by
  have hτ' : (0 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hj' : (12 * j : ℝ) < W S := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have a : |(W S : ℝ) - 24 * j - 13| ≤ 14 * W S := by rw [abs_le]; constructor <;> linarith
  have b : (τ : ℝ) * W S ≤ τ * (W S) ^ 2 := by
    rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hW1
  unfold bS
  rw [abs_mul, abs_of_nonneg hτ']
  calc (τ : ℝ) * |(W S : ℝ) - 24 * j - 13| ≤ τ * (14 * W S) := mul_le_mul_of_nonneg_left a hτ'
    _ ≤ 1 := by nlinarith

/-- **A block with an output**: the nominal chain plus the lift of the output and of the posts. -/
theorem blockM (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {j : ℕ} (hj : j < nB S)
    (hnP : ∀ r t σ, (blocks S)[j]? ≠ some (.fP r t σ)) :
    trap (rp0 S τ (12 * j) :: blk0 S τ j ++ [rp0 S τ (12 * (j + 1))]) + 6 * I.η (12 * j + 6) +
        I.η (12 * j) + I.η (12 * (j + 1)) - I.B ≤
      trap (I.rp (12 * j) :: I.blk j ++ [I.rp (12 * (j + 1))]) := by
  have hblk : I.blk j = [I.rp (12 * j + 6)] ∧ blk0 S τ j = [rp0 S τ (12 * j + 6)] := by
    obtain ⟨b, hb⟩ := blocks_some hj
    unfold blk blk0
    rw [hb]
    cases b with
    | fP r t σ => exact absurd hb (hnP r t σ)
    | lin _ => exact ⟨rfl, rfl⟩
    | fB _ _ _ => exact ⟨rfl, rfl⟩
  rw [hblk.1, hblk.2]
  simp only [List.cons_append, List.nil_append]
  have hB0 := B_nonneg (I := I) hW
  have hB4 := B_le (I := I) hW
  have sO : 12 * j < W S := by unfold W; omega
  have sM : 12 * j + 6 < W S := by unfold W; omega
  have sE : 12 * (j + 1) < W S := by unfold W; omega
  have tO := tipY_abs hs.τ0 sO
  have tE := tipY_abs hs.τ0 sE
  have xM := X_top (I := I) hW sM
  have key := trap3_ge (o1 := ((12 * j : ℕ) : ℝ) + 1 / 2) (o2 := (tipY S τ (12 * j) : ℝ))
    (a1 := I.X (12 * j) (H n - 1)) (a2 := I.Y (12 * j) (H n - 1))
    (q1 := ((12 * j + 6 : ℕ) : ℝ) + 1 / 2) (q2 := (tipY S τ (12 * j + 6) : ℝ))
    (c1 := I.X (12 * j + 6) (H n - 1)) (c2 := I.Y (12 * j + 6) (H n - 1))
    (e1 := ((12 * (j + 1) : ℕ) : ℝ) + 1 / 2) (e2 := (tipY S τ (12 * (j + 1)) : ℝ))
    (d1 := I.X (12 * (j + 1)) (H n - 1)) (d2 := I.Y (12 * (j + 1)) (H n - 1))
    (h := (τ : ℝ) * (W S : ℝ) ^ 2) (B := I.B) (δ := δ)
    (by push_cast; linarith) (by push_cast; linarith)
    (X_top hW sO) (X_top hW sE) (by linarith) (by linarith)
    (η_post hW hs sO) (η_post hW hs sE) (I.sY _ _)
    tO (tipY_abs hs.τ0 sM) tE
  have e6 : ((((12 * (j + 1) : ℕ) : ℝ) + 1 / 2) - (((12 * j : ℕ) : ℝ) + 1 / 2)) / 2 = 6 := by
    push_cast; ring
  rw [e6] at key
  have hd : |((tipY S τ (12 * j) : ℝ) - tipY S τ (12 * (j + 1))) / 2| ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by
    have := abs_le.1 tO; have := abs_le.1 tE
    rw [abs_le]; constructor <;> linarith
  have m1 := neg_abs_le (((tipY S τ (12 * j) : ℝ) - tipY S τ (12 * (j + 1))) / 2 *
    I.X (12 * j + 6) (H n - 1))
  have m2 := abs_mul_le_of hd xM
  have m3 : (τ : ℝ) * (W S : ℝ) ^ 2 * (2 * I.B) ≤ 1 / 100 * (2 * I.B) :=
    mul_le_mul_of_nonneg_right hh (by linarith)
  have m4 : (4 * ((τ : ℝ) * (W S : ℝ) ^ 2) + 2 * δ) * I.B ≤ 6 / 100 * I.B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  unfold Ineqs.rp rp0 Ineqs.η
  linarith

/-- The chain over a `P`-block: the chord to `Q`, and the triangle of `P` when it is above. -/
theorem trap_blkP {j r t : ℕ} {σ : Bool} (hb : (blocks S)[j]? = some (.fP r t σ)) :
    trap (I.rp (12 * j) :: I.blk j ++ [I.rp (12 * (j + 1))]) =
      trap [I.rp (12 * j), I.tp (j - S.lin.length + 1), I.rp (12 * (j + 1))] +
        max 0 (crs (I.rp (12 * j)) (I.tp (j - S.lin.length)) (I.tp (j - S.lin.length + 1)) / 2) := by
  unfold blk
  rw [hb]
  dsimp only
  split_ifs with hP
  · unfold takeP at hP
    simp only [List.cons_append, List.nil_append]
    rw [trap4, max_eq_right (by linarith)]
  · unfold takeP at hP
    simp only [List.cons_append, List.nil_append]
    rw [max_eq_left (by linarith), add_zero]

/-- **A `P`-block**: the nominal chain plus the first order terms of `Q`, the triangle of `P`, and
the lifts of the posts. -/
theorem blockP (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {j r t : ℕ} {σ : Bool}
    (hb : (blocks S)[j]? = some (.fP r t σ)) :
    trap (rp0 S τ (12 * j) :: blk0 S τ j ++ [rp0 S τ (12 * (j + 1))]) +
        6 * I.yT (j - S.lin.length + 1) - 6 * bS S τ j * I.xT (j - S.lin.length + 1) +
        max 0 (crs (I.rp (12 * j)) (I.tp (j - S.lin.length)) (I.tp (j - S.lin.length + 1)) / 2) +
        I.η (12 * j) + I.η (12 * (j + 1)) - I.B ≤
      trap (I.rp (12 * j) :: I.blk j ++ [I.rp (12 * (j + 1))]) := by
  rw [trap_blkP hb]
  have hblk0 : blk0 S τ j = [tp0 S τ (j - S.lin.length + 1)] := by unfold blk0; rw [hb]
  rw [hblk0]
  simp only [List.cons_append, List.nil_append]
  have hj := blocks_lt hb
  obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
  obtain ⟨-, h8⟩ := triBlock_fP hb
  have hB0 := B_nonneg (I := I) hW
  have hB4 := B_le (I := I) hW
  have sO : 12 * j < W S := by unfold W; omega
  have sE : 12 * (j + 1) < W S := by unfold W; omega
  have hq1 : ((tipT S τ (j - S.lin.length + 1)).1 : ℝ) = 12 * j + 8 := by
    rw [tipT_fst, h8]; push_cast; ring
  have key := trap3_ge (o1 := ((12 * j : ℕ) : ℝ) + 1 / 2) (o2 := (tipY S τ (12 * j) : ℝ))
    (a1 := I.X (12 * j) (H n - 1)) (a2 := I.Y (12 * j) (H n - 1))
    (q1 := ((tipT S τ (j - S.lin.length + 1)).1 : ℝ))
    (q2 := ((tipT S τ (j - S.lin.length + 1)).2 : ℝ))
    (c1 := I.xT (j - S.lin.length + 1)) (c2 := I.yT (j - S.lin.length + 1))
    (e1 := ((12 * (j + 1) : ℕ) : ℝ) + 1 / 2) (e2 := (tipY S τ (12 * (j + 1)) : ℝ))
    (d1 := I.X (12 * (j + 1)) (H n - 1)) (d2 := I.Y (12 * (j + 1)) (H n - 1))
    (h := (τ : ℝ) * (W S : ℝ) ^ 2) (B := I.B) (δ := δ)
    (by rw [hq1]; push_cast; linarith) (by rw [hq1]; push_cast; linarith)
    (X_top hW sO) (X_top hW sE) (by have := I.sxT (j - S.lin.length + 1); linarith) (by linarith)
    (η_post hW hs sO) (η_post hW hs sE) (I.syT _)
    (tipY_abs hs.τ0 sO) (tipT_abs hs.τ0 hjt) (tipY_abs hs.τ0 sE)
  have e6 : ((((12 * (j + 1) : ℕ) : ℝ) + 1 / 2) - (((12 * j : ℕ) : ℝ) + 1 / 2)) / 2 = 6 := by
    push_cast; ring
  rw [e6, tipY_post_diff] at key
  have m4 : (4 * ((τ : ℝ) * (W S : ℝ) ^ 2) + 2 * δ) * I.B ≤ 6 / 100 * I.B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  unfold Ineqs.rp rp0 Ineqs.η Ineqs.tp tp0 bS
  linarith

/-! ## The excess of a block -/

/-- **The excess** of block `k` over the nominal chain: nonnegative, and zero only when its test
holds (at `B = 0`). -/
noncomputable def exc (I : Ineqs S n τ δ) (k : ℕ) : ℝ :=
  match (blocks S)[k]? with
  | some (.lin l) => 6 * max 0 (l.val ((τ : ℝ) ^ 2) I.u)
  | some (.fP _ t σ) =>
    6 * (I.yT (k - S.lin.length + 1) - kk * I.u t * ((sgn σ : ℝ) * DD + sCo S k * τ)) -
      6 * bS S τ k * (I.xT (k - S.lin.length + 1) - kk * I.u t) + 3672 * I.B +
      max 0 (crs (I.rp (12 * k)) (I.tp (k - S.lin.length)) (I.tp (k - S.lin.length + 1)) / 2) +
      I.η (12 * k) / 2
  | _ => 0

/-- The value carried by a balance block. -/
noncomputable def balT (I : Ineqs S n τ δ) (j : ℕ) : ℝ :=
  match (blocks S)[j]? with
  | some (.fB _ t σ) => 6 * I.bal t σ
  | _ => 0

theorem exc_nonneg (hW : WF S n) (hs : Sm S τ τ) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (k : ℕ) : 0 ≤ I.exc k := by
  unfold exc
  rcases hb : (blocks S)[k]? with _ | b
  · exact le_rfl
  cases b with
  | lin l => dsimp only; have := le_max_left 0 (l.val ((τ : ℝ) ^ 2) I.u); linarith
  | fB _ _ _ => exact le_rfl
  | fP r t σ =>
    dsimp only
    have hk := blocks_lt hb
    obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
    have hq := supQ (I := I) hW hs hb
    have hb1 := bS_abs hs.τ0 hh (j := k) (by unfold W; omega)
    have g1 : (1 : ℝ) < gOf S (k - S.lin.length + 1) := by exact_mod_cast gOf_gt (S := S) _
    have hp := η_post (I := I) hW hs (j := k) (by unfold W; omega)
    have hm := le_max_left 0 (crs (I.rp (12 * k)) (I.tp (k - S.lin.length))
      (I.tp (k - S.lin.length + 1)) / 2)
    generalize I.xT (k - S.lin.length + 1) - kk * I.u t = x at *
    have a1 : bS S τ k * x ≤ |bS S τ k| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have a2 : |bS S τ k| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
    have a3 : 1 * |x| ≤ (gOf S (k - S.lin.length + 1) : ℝ) * |x| :=
      mul_le_mul_of_nonneg_right g1.le (abs_nonneg _)
    linarith

theorem bal_cancel (t : ℕ) (σ : Bool) (j : ℕ) :
    6 * ((kk : ℝ) * I.u t * ((sgn σ : ℝ) * DD + sCo S j * τ)) - 6 * bS S τ j * (kk * I.u t) +
      6 * I.bal t σ = 0 := by
  unfold bal bS sCo; push_cast; ring

theorem balT_succ {j : ℕ} {b : Blk} (hb : (blocks S)[j]? = some b)
    (hnP : ∀ r t σ, b ≠ .fP r t σ) : I.balT (j + 1) = 0 := by
  unfold balT
  rcases h : (blocks S)[j + 1]? with _ | b'
  · rfl
  cases b' with
  | lin _ => rfl
  | fP _ _ _ => rfl
  | fB r t σ =>
    have := (blocks_fB_prev h).2
    rw [Nat.add_sub_cancel, hb] at this
    exact absurd (Option.some.inj this) (hnP r t σ)

/-- **The chain over the last `m` blocks**, against the nominal one. -/
theorem chain_ge (hW : WF S n) (hs : Sm S τ τ) (hδ : δ ≤ 1 / 100)
    (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100) {k : ℕ} (hk : k < nB S) :
    ∀ m j, j + m = nB S →
      trap (chn0 S τ m j ++ [((W S : ℝ), 0)]) + I.η (12 * j) / 16 + I.η (W S - 1) / 16 +
          I.balT j + (if j ≤ k then I.exc k else 0) - 4000 * (m + 1) * I.B ≤
        trap (I.chn m j ++ [((W S : ℝ) + I.rr, I.eR)]) := by
  have hB0 := B_nonneg (I := I) hW
  have hB4 := B_le (I := I) hW
  intro m
  induction m with
  | zero =>
    intro j hj
    simp only [add_zero] at hj
    subst hj
    have hW1 : 12 * nB S = W S - 1 := by unfold W; omega
    have hbal : I.balT (nB S) = 0 := by unfold balT; rw [blocks_nB]
    rw [hbal, if_neg (by omega)]
    simp only [chn0, Ineqs.chn, List.cons_append, List.nil_append]
    have sO : 12 * nB S < W S := by unfold W; omega
    have key := trap2_ge (o1 := ((12 * nB S : ℕ) : ℝ) + 1 / 2) (o2 := (tipY S τ (12 * nB S) : ℝ))
      (a1 := I.X (12 * nB S) (H n - 1)) (a2 := I.Y (12 * nB S) (H n - 1))
      (e1 := (W S : ℝ)) (e2 := 0) (c1 := I.rr) (c2 := I.eR)
      (h := (τ : ℝ) * (W S : ℝ) ^ 2) (K := 2 * I.B)
      (by rw [hW1]; push_cast [Nat.one_le_iff_ne_zero.2 (by unfold W; omega : W S ≠ 0)]; linarith)
      (X_top hW sO) (by have := B_ge_U (I := I) hW; unfold U at this
                        have := abs_nonneg I.l; linarith)
      (by linarith) (η_post hW hs sO) I.eR0 (tipY_abs hs.τ0 sO)
      (by rw [abs_zero]; exact mul_nonneg (by exact_mod_cast hs.τ0) (by positivity))
    have m1 : (τ : ℝ) * (W S : ℝ) ^ 2 * (2 * I.B) ≤ 1 / 100 * (2 * I.B) :=
      mul_le_mul_of_nonneg_right hh (by linarith)
    have hp := η_post (I := I) hW hs sO
    have e0 := I.eR0
    rw [hW1] at hp ⊢
    simp only [zero_add] at key
    unfold Ineqs.rp rp0 Ineqs.η at *
    rw [hW1] at key
    push_cast at key ⊢
    linarith
  | succ m ih =>
    intro j hj
    have hjB : j < nB S := by omega
    rw [trap_chn0, I.trap_chn]
    have ihj := ih (j + 1) (by omega)
    have sO : 12 * j < W S := by unfold W; omega
    have sE : 12 * (j + 1) < W S := by unfold W; omega
    have hpO := η_post (I := I) hW hs sO
    have hpE := η_post (I := I) hW hs sE
    have hex := exc_nonneg (I := I) hW hs hh k
    have hm : (4000 : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * I.B = 4000 * ((m : ℝ) + 1) * I.B + 4000 * I.B := by
      push_cast; ring
    rw [hm]
    obtain ⟨b, hb⟩ := blocks_some hjB
    cases b with
    | lin l =>
      have hblk := blockM (I := I) hW hs hδ hh hjB (by intro r t σ; rw [hb]; simp)
      have hη := η_lin (I := I) hW hs hb
      have h0 : I.balT j = 0 := by unfold balT; rw [hb]
      have h1 : I.balT (j + 1) = 0 := balT_succ hb (by intro r t σ; simp)
      rw [h0]; rw [h1] at ihj
      have hmx := le_max_left 0 (l.val ((τ : ℝ) ^ 2) I.u)
      have hexj : I.exc j = 6 * max 0 (l.val ((τ : ℝ) ^ 2) I.u) := by unfold exc; rw [hb]
      by_cases hjk : j + 1 ≤ k
      · rw [if_pos (by omega)]; rw [if_pos hjk] at ihj; linarith
      · rw [if_neg hjk] at ihj
        by_cases hjk' : j ≤ k
        · have : j = k := by omega
          subst this
          rw [if_pos hjk', hexj]; linarith
        · rw [if_neg hjk']; linarith
    | fB r t σ =>
      have hblk := blockM (I := I) hW hs hδ hh hjB (by intro r t σ; rw [hb]; simp)
      have hη := η_bal (I := I) hW hs hb
      have h0 : I.balT j = 6 * I.bal t σ := by unfold balT; rw [hb]
      have h1 : I.balT (j + 1) = 0 := balT_succ hb (by intro r t σ; simp)
      have hexj : I.exc j = 0 := by unfold exc; rw [hb]
      rw [h0]; rw [h1] at ihj
      by_cases hjk : j + 1 ≤ k
      · rw [if_pos (by omega)]; rw [if_pos hjk] at ihj; linarith
      · rw [if_neg hjk] at ihj
        by_cases hjk' : j ≤ k
        · have : j = k := by omega
          subst this
          rw [if_pos hjk', hexj]; linarith
        · rw [if_neg hjk']; linarith
    | fP r t σ =>
      have hblk := blockP (I := I) hW hs hδ hh hb
      have h0 : I.balT j = 0 := by unfold balT; rw [hb]
      have h1 : I.balT (j + 1) = 6 * I.bal t σ := by unfold balT; rw [blocks_fP_succ hb]
      have hc := bal_cancel (I := I) t σ j
      have hexj : I.exc j =
          6 * (I.yT (j - S.lin.length + 1) - kk * I.u t * ((sgn σ : ℝ) * DD + sCo S j * τ)) -
            6 * bS S τ j * (I.xT (j - S.lin.length + 1) - kk * I.u t) + 3672 * I.B +
            max 0 (crs (I.rp (12 * j)) (I.tp (j - S.lin.length)) (I.tp (j - S.lin.length + 1)) / 2) +
            I.η (12 * j) / 2 := by unfold exc; rw [hb]
      have hexj0 := exc_nonneg (I := I) hW hs hh j
      rw [h0]; rw [h1] at ihj
      by_cases hjk : j + 1 ≤ k
      · rw [if_pos (by omega)]; rw [if_pos hjk] at ihj
        rw [hexj] at hexj0; linarith
      · rw [if_neg hjk] at ihj
        by_cases hjk' : j ≤ k
        · have : j = k := by omega
          subst this
          rw [if_pos hjk', hexj]; linarith
        · rw [if_neg hjk']; rw [hexj] at hexj0; linarith

end Ineqs

end

end Hull.Cham.Lay