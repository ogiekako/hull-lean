import Cham.Close

/-!
# The output cells are close to the cells of the zero tiling
-/

namespace Hull.Cham.Lay

open Sig Matrix Set

variable {S : Sys} {n : ℕ}

/-- The Hausdorff scale factor: the output is within `τ Cδ` of the zero tiling. -/
def Cδ (S : Sys) : ℚ := 10 ^ 10 * (W S) ^ 2

theorem Cδ_ge : 3 / alpha S ≤ Cδ S := by
  unfold Cδ alpha
  have hW : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  rw [div_div_eq_mul_div, div_one]; nlinarith

theorem alpha_le_one : alpha S ≤ 1 := by
  have := alpha_le (S := S); linarith [show (1 : ℚ) / 10 ^ 9 ≤ 1 by norm_num]

theorem abs_cast_le {x y d : ℚ} (h : |x - y| ≤ d) : |(x : ℝ) - y| ≤ (d : ℝ) := by
  exact_mod_cast h

theorem Yt_close (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) (r s : ℕ) :
    |Yt S n τ r s - Yt S n 0 r s| ≤ τ := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have e : Yt S n τ r s - Yt S n 0 r s = ∑ q ∈ Par (W S) (H n),
      if q.2 = r ∧ q.1 ≤ s then (aY (lamt S n τ) q - aY (lamt S n 0) q) *
        (1 / (Nb S n : ℚ)) ^ rkY S n q else 0 := by
    have e1 : Yt S n τ r s = r + ∑ q ∈ Par (W S) (H n),
        if q.2 = r ∧ q.1 ≤ s then aY (lamt S n τ) q * (1 / (Nb S n : ℚ)) ^ rkY S n q else 0 := by
      unfold Yt Yq par; ring
    have e2 : Yt S n 0 r s = r + ∑ q ∈ Par (W S) (H n),
        if q.2 = r ∧ q.1 ≤ s then aY (lamt S n 0) q * (1 / (Nb S n : ℚ)) ^ rkY S n q else 0 := by
      unfold Yt Yq par; ring
    rw [e1, e2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [e]
  have hx : (1 : ℚ) / Nb S n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Nb_pos (by norm_num)]
    have := Nb_ge (S := S) (n := n)
    have : (1 : ℚ) ≤ (W S + 1) * (H n + 1) := by
      have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
      nlinarith
    nlinarith
  have hx0 : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  have hτ := hs.τ0
  have hC : ∀ q ∈ Par (W S) (H n), |aY (lamt S n τ) q - aY (lamt S n 0) q| ≤ 3 * (W S + 9) * τ := by
    intro q _
    unfold aY
    split_ifs
    · simp; positivity
    · unfold lamt lamT
      rcases hst : step S q.2 q.1 with _ | st
      · simp; positivity
      · simp only [mul_zero, add_zero]
        rw [show -(st.lam0 + st.lam1 * τ) - -st.lam0 = -(st.lam1 * τ) by ring, abs_neg, abs_mul,
          abs_of_nonneg hτ]
        exact mul_le_mul_of_nonneg_right (step_lam1 hst) hτ
  refine (abs_sum_le (rkY_inj hW2) (fun q hq => rkY_pos hq) hx0 hx (by positivity) hC _).trans ?_
  have hN := Nb_ge (S := S) (n := n)
  have hNp := Nb_pos (S := S) (n := n)
  have hW0 : (0 : ℚ) ≤ W S := by positivity
  have hH0 : (0 : ℚ) ≤ H n := by positivity
  rw [show 3 * (↑(W S) + 9) * τ * (2 * (1 / ↑(Nb S n))) = τ * (6 * (W S + 9) / Nb S n) by ring]
  apply mul_le_of_le_one_right hτ
  rw [div_le_one hNp]
  nlinarith

theorem fl_le_tau (hW : WF S n) {τ hc : ℚ} (hs : Sm S τ hc) (s : ℕ) : |fl S τ s| ≤ τ := by
  obtain ⟨b1, b2⟩ := floor_bd hW s
  have hk := κ_le' (S := S)
  have hτ1 : τ ≤ 1 / 10 ^ 12 := hs.τκ.trans hk
  have hτ0 := hs.τ0
  have hMf : (Mf : ℚ) = 100000 := rfl
  unfold fl
  have t2 : 0 ≤ τ ^ 2 := by positivity
  have t4 : 0 ≤ τ ^ 4 := by positivity
  have e2 : τ ^ 2 ≤ τ * (1 / 10 ^ 12) := by rw [sq]; exact mul_le_mul_of_nonneg_left hτ1 hτ0
  have e4 : τ ^ 4 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 (by linarith) (by norm_num)
  calc |(floor S s).1 * τ ^ 2 + (floor S s).2 * τ ^ 4|
      ≤ |(floor S s).1| * τ ^ 2 + |(floor S s).2| * τ ^ 4 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg t2, abs_of_nonneg t4]
    _ ≤ Mf * τ ^ 2 + 4 * τ ^ 2 := by
        have : |(floor S s).2| * τ ^ 4 ≤ 4 * τ ^ 2 :=
          mul_le_mul b2 e4 t4 (by norm_num)
        nlinarith [abs_nonneg (floor S s).1]
    _ ≤ τ := by rw [hMf]; nlinarith

/-- The coordinates of an output cell differ from the zero tiling by at most `τ Cδ`. -/
theorem cg_close (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) {s r : ℕ} (hsW : s < W S)
    (hrH : r < H n) (out : Bool) :
    (cg S n τ τ out s r).Close (cg S n 0 0 false s r) ((τ * Cδ S : ℚ) : ℝ) := by
  have hτ := hs.τ0
  have hα := alpha_pos (S := S)
  have hα1 := alpha_le_one (S := S)
  have hC := Cδ_ge (S := S)
  set D := τ * Cδ S with hD
  have hD3 : τ * (3 / alpha S) ≤ D := mul_le_mul_of_nonneg_left hC hτ
  have hal := alpha_le (S := S)
  have h3' : (3000 : ℚ) ≤ 3 / alpha S := by
    rw [le_div_iff₀ hα]; linarith
  have h5 : 5 * τ ≤ D := by nlinarith
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by nlinarith : (0 : ℚ) ≤ D)
  have hY := Yt_close hW hs
  have hdel0 : ∀ r s, del S 0 r s = 0 := del_zero
  have hanc : ∀ a, a < n → τ / aL S n a ≤ τ * (2 / alpha S) ∧ τ / aR S n a ≤ τ * (2 / alpha S) := by
    intro a ha
    obtain ⟨l1, -⟩ := aL_mem hW ha
    obtain ⟨r1, -⟩ := aR_mem hW ha
    have hl : 0 < aL S n a := by linarith
    have hr : 0 < aR S n a := by linarith
    constructor
    · rw [div_le_iff₀ hl]
      have : 2 / alpha S * aL S n a ≥ 1 := by rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hα]; linarith
      nlinarith
    · rw [div_le_iff₀ hr]
      have : 2 / alpha S * aR S n a ≥ 1 := by rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hα]; linarith
      nlinarith
  have hanc0 : ∀ a, 0 ≤ τ / aL S n a ∧ 0 ≤ τ / aR S n a := fun a => by
    unfold aL aR alpha; constructor <;> positivity
  have h2a : τ * (2 / alpha S) + τ ≤ D := by
    have : τ * (2 / alpha S) + τ ≤ τ * (3 / alpha S) := by
      rw [show τ * (3 / alpha S) = τ * (2 / alpha S) + τ * (1 / alpha S) by ring]
      have : 1 ≤ 1 / alpha S := by rw [le_div_iff₀ hα]; linarith
      nlinarith
    linarith
  have htri : ∀ j, |(1 / 5 - τ) / gOf S j - (1 / 5 - 0) / gOf S j| ≤ τ := fun j => by
    have g1 := gOf_gt (S := S) j
    rw [show (1 / 5 - τ) / gOf S j - (1 / 5 - 0) / gOf S j = -(τ / gOf S j) by ring, abs_neg,
      abs_of_nonneg (div_nonneg hτ (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith
  have hfl := fl_le_tau hW hs s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply abs_cast_le
    show |(if paired n r ∧ s = 0 then τ else Xq S n r s) - (if paired n r ∧ s = 0 then 0 else Xq S n r s)| ≤ D
    split_ifs <;> simp [abs_of_nonneg hτ] <;> linarith
  · apply abs_cast_le
    show |(if paired n r ∧ s + 1 = W S then (W S : ℚ) - τ else Xq S n r (s + 1)) -
      (if paired n r ∧ s + 1 = W S then (W S : ℚ) - 0 else Xq S n r (s + 1))| ≤ D
    split_ifs <;> simp [abs_of_nonneg hτ] <;> linarith
  · apply abs_cast_le
    show |(if r = 0 then -fl S τ s else Yt S n τ r s) - (if r = 0 then -fl S 0 s else Yt S n 0 r s)| ≤ D
    split_ifs
    · have : fl S 0 s = 0 := by unfold fl; ring
      rw [this, neg_zero, sub_zero, abs_neg]; linarith
    · linarith [hY r s]
  · apply abs_cast_le
    show |(if r + 1 = H n then (H n : ℚ) - τ else Yt S n τ (r + 1) s) -
      (if r + 1 = H n then (H n : ℚ) - 0 else Yt S n 0 (r + 1) s)| ≤ D
    split_ifs
    · simp [abs_of_nonneg hτ]; linarith
    · linarith [hY (r + 1) s]
  · simp only [cg]
    split_ifs with h1 h2
    · obtain ⟨d0, d1⟩ := del_div hW hs h1.1 hrH h1.2 hsW
      obtain ⟨e0, e1⟩ := del_bd (S := S) hτ r s
      simp only [OClose, hdel0, zero_div, add_zero]
      constructor
      · apply abs_cast_le; rw [add_sub_cancel_left, abs_of_nonneg d0]; linarith
      · apply abs_cast_le
        have := abs_le.1 (hY r (s - 1))
        rw [abs_le]; constructor <;> linarith
    · rcases ha : ancOf n r with _ | a
      · trivial
      · obtain ⟨-, ha'⟩ := ancOf_spec ha
        obtain ⟨k1, -⟩ := hanc a ha'
        have k0 := (hanc0 a).1
        simp only [Option.map_some, OClose, zero_div, sub_zero, sub_self, abs_zero]
        refine ⟨hD0, ?_⟩
        apply abs_cast_le
        have := abs_le.1 (hY r 0)
        rw [abs_le]; constructor <;> linarith
    · trivial
  · simp only [cg]
    split_ifs with h1
    · rcases ha : ancOf n r with _ | a
      · trivial
      · obtain ⟨-, ha'⟩ := ancOf_spec ha
        obtain ⟨-, k1⟩ := hanc a ha'
        have k0 := (hanc0 a).2
        simp only [Option.map_some, OClose, zero_div, sub_zero, sub_self, abs_zero]
        refine ⟨hD0, ?_⟩
        apply abs_cast_le
        have := abs_le.1 (hY r (W S - 1))
        rw [abs_le]; constructor <;> linarith
    · trivial
  · simp only [cg]
    split_ifs with h1 h2 h3
    · obtain ⟨d0, d1⟩ := del_div hW hs (r := r + 1) (s := s + 1) (by omega) h1.1 (by omega) h1.2
      obtain ⟨e0, e1⟩ := del_bd (S := S) hτ (r + 1) (s + 1)
      simp only [OClose, hdel0, zero_div, sub_zero]
      constructor
      · apply abs_cast_le
        have := abs_le.1 (hY (r + 1) (s + 1))
        rw [abs_le]; constructor <;> linarith
      · apply abs_cast_le; rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg d0]; linarith
    · rcases ha : ancOf n (r + 1) with _ | a
      · trivial
      · obtain ⟨-, ha'⟩ := ancOf_spec ha
        obtain ⟨-, k1⟩ := hanc a ha'
        have k0 := (hanc0 a).2
        simp only [Option.map_some, OClose, zero_div, add_zero, sub_self, abs_zero]
        refine ⟨?_, hD0⟩
        apply abs_cast_le
        have := abs_le.1 (hY (r + 1) (W S - 1))
        rw [abs_le]; constructor <;> linarith
    · rcases ha : triOf S (s + 1) with _ | j
      · trivial
      · simp only [Option.map_some, OClose, sub_self, abs_zero]
        refine ⟨hD0, ?_⟩
        apply abs_cast_le
        have := htri j
        rw [show Xq S n (H n - 1) (s + 1) - (1 / 5 - τ) / gOf S j -
          (Xq S n (H n - 1) (s + 1) - (1 / 5 - 0) / gOf S j) =
          -((1 / 5 - τ) / gOf S j - (1 / 5 - 0) / gOf S j) by ring, abs_neg]
        linarith
    · trivial
  · simp only [cg]
    split_ifs with h1 h2
    · rcases ha : ancOf n (r + 1) with _ | a
      · trivial
      · obtain ⟨-, ha'⟩ := ancOf_spec ha
        obtain ⟨k1, -⟩ := hanc a ha'
        have k0 := (hanc0 a).1
        simp only [Option.map_some, OClose, zero_div, add_zero, sub_self, abs_zero]
        refine ⟨hD0, ?_⟩
        apply abs_cast_le
        have := abs_le.1 (hY (r + 1) 0)
        rw [abs_le]; constructor <;> linarith
    · rcases ha : triOf S s with _ | j
      · trivial
      · simp only [Option.map_some, OClose, sub_self, abs_zero]
        refine ⟨?_, hD0⟩
        apply abs_cast_le
        have := htri j
        rw [show Xq S n (H n - 1) s + (1 / 5 - τ) / gOf S j -
          (Xq S n (H n - 1) s + (1 / 5 - 0) / gOf S j) =
          (1 / 5 - τ) / gOf S j - (1 / 5 - 0) / gOf S j by ring]
        linarith
    · trivial

theorem tipY_bd {τ : ℚ} (hτ : 0 ≤ τ) {s : ℕ} (hs : s < W S) :
    0 ≤ tipY S τ s ∧ tipY S τ s ≤ τ * Cδ S := by
  have hs' : (s : ℚ) + 1 ≤ W S := by exact_mod_cast hs
  have hs0 : (0 : ℚ) ≤ s := by positivity
  unfold tipY
  have a1 : (0 : ℚ) ≤ (s + 1 / 2) * (W S - s - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  refine ⟨by rw [mul_assoc]; exact mul_nonneg hτ a1, ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hτ
  unfold Cδ
  have hW1 : (1 : ℚ) ≤ W S := by linarith
  nlinarith

/-- The roof of an output cell lies over the flat top of the template cell. -/
theorem roof_spec (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) {s r : ℕ} (hsW : s < W S)
    (t : ℚ × ℚ) (ht : (cg S n τ τ true s r).roof = some t) :
    (cg S n 0 0 false s r).ne = none ∧ (cg S n 0 0 false s r).nw = none ∧
      (cg S n 0 0 false s r).xL ≤ t.1 ∧ t.1 ≤ (cg S n 0 0 false s r).xR ∧
      |((t.2 : ℚ) : ℝ) - (cg S n 0 0 false s r).yT| ≤ ((τ * Cδ S : ℚ) : ℝ) := by
  have ht' : (if true = true ∧ r + 1 = H n ∧ top S s ≠ .plain then
      some ((s : ℚ) + 1 / 2, (H n : ℚ) + tipY S τ s) else none) = some t := ht
  split_ifs at ht' with hc
  cases ht'
  obtain ⟨-, hr1, htop⟩ := hc
  have h12 := top_spec htop
  have hrr : r = H n - 1 := by omega
  have hnp : ¬ paired n r := hrr ▸ not_paired_top
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have hβ := βq_le hW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (if r + 1 < H n ∧ s + 1 < W S then _ else if s + 1 = W S then _ else
      if r + 1 = H n then _ else none) = none
    rw [if_neg (by omega), hr1, ancOf_H, triOf_none_of_top (by omega)]
    simp
  · show (if s = 0 then _ else if r + 1 = H n then _ else none) = none
    rw [hr1, ancOf_H, triOf_none_of_top (by omega)]
    simp
  · rw [xL_of (h := fun h => hnp h.1)]
    have := abs_le.1 (nearX_q (S := S) (n := n) r s hW2)
    dsimp only; linarith
  · rw [xR_of (h := fun h => hnp h.1)]
    have := abs_le.1 (nearX_q (S := S) (n := n) r (s + 1) hW2)
    push_cast at this
    dsimp only; linarith
  · rw [yT_hc (h := hr1)]
    apply abs_cast_le
    obtain ⟨b0, b1⟩ := tipY_bd (S := S) hs.τ0 hsW
    rw [sub_zero, add_sub_cancel_left, abs_of_nonneg b0]; exact b1

/-- **The output cells are within `τ Cδ` of the zero tiling.** -/
theorem cell_thick (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) (k : Cell (tmpl S n).D) :
    (outV hW hs hτ (.cell k)).set ⊆ Thick (tmplV hW (.cell k)).set ((τ * Cδ S : ℚ) : ℝ) ∧
      (tmplV hW (.cell k)).set ⊆ Thick (outV hW hs hτ (.cell k)).set ((τ * Cδ S : ℚ) : ℝ) :=
  CellG.Close.thick (cg_good hW hs (cellW k) (cellH k) (fun _ => hτ))
    (cg_good hW sm_zero (cellW k) (cellH k) (fun h => by cases h))
    (cg_close hW hs (cellW k) (cellH k) true) cg0_roof (roof_spec hW hs (cellW k))

theorem Cδ_ge_one : 1 ≤ Cδ S := by
  unfold Cδ
  have : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  nlinarith

/-- **Every output piece is within `τ Cδ` of its piece of the zero tiling.** -/
theorem piece_thick (hW : WF S n) {τ : ℚ} (hs : Sm S τ τ) (hτ : 0 < τ) (k : Pc (tmpl S n)) :
    (outV hW hs hτ k).set ⊆ Thick (tmplV hW k).set ((τ * Cδ S : ℚ) : ℝ) ∧
      (tmplV hW k).set ⊆ Thick (outV hW hs hτ k).set ((τ * Cδ S : ℚ) : ℝ) := by
  have hC := Cδ_ge_one (S := S)
  have hτD : τ ≤ τ * Cδ S := le_mul_of_one_le_right hτ.le hC
  have hδ : (0 : ℝ) ≤ ((τ * Cδ S : ℚ) : ℝ) := by exact_mod_cast (by positivity : (0 : ℚ) ≤ τ * Cδ S)
  have hY : ∀ r s, |((Yt S n τ r s : ℚ) : ℝ) - ((Yq S n (lam0 S n) r s : ℚ) : ℝ)| ≤
      ((τ * Cδ S : ℚ) : ℝ) := fun r s => by
    apply abs_cast_le
    rw [← Yt_zero']
    exact (Yt_close hW hs r s).trans hτD
  cases k with
  | base => exact thick_refl hδ
  | wl => exact thick_refl hδ
  | wr => exact thick_refl hδ
  | cell k => exact cell_thick hW hs hτ k
  | ancL i => exact Pc'.ancL_thick (h := aL_pos hW i.2) (hY _ _)
  | ancR i => exact Pc'.ancR_thick (h := aR_pos hW i.2) (hY _ _)
  | top j =>
    have hj : (j : ℕ) < nT S := j.2
    have g1 := gOf_gt (S := S) j
    obtain ⟨x1, x2⟩ := top_tip_x (τ := 0) hW (by norm_num) hj
    obtain ⟨y0, y1⟩ := tipT_snd hτ.le hj
    have hτ10 : τ ≤ 1 / 10 := by have := hs.τκ.trans κ_le'; linarith
    have hτ5 : τ < 1 / 5 := by linarith
    refine Pc'.top_thick (he := div_pos (by linarith) (gOf_pos _))
      (he0 := div_pos (by norm_num) (gOf_pos _)) (hc5 := hτ5) (hc50 := by norm_num)
      (ht0 := fun _ h => by cases h) (ht := ?_) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      cases ht
      obtain ⟨h1, h2⟩ := top_tip_x (τ := τ) hW hτ10 hj
      refine ⟨by rw [tipT_fst]; exact h1, by rw [tipT_fst]; exact h2, ?_⟩
      dsimp only; linarith
    · apply abs_cast_le
      rw [show (1 / 5 - τ) / gOf S j - (1 / 5 - 0) / gOf S j = -(τ / gOf S j) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hτ.le (by linarith)), div_le_iff₀ (by linarith)]
      nlinarith
    · rw [abs_of_nonneg (by exact_mod_cast hτ.le)]; exact_mod_cast hτD
    · rw [tipT_fst]; exact x1.le
    · rw [tipT_fst]; exact x2.le
    · apply abs_cast_le
      rw [add_sub_cancel_left, abs_of_nonneg y0]
      refine y1.trans (mul_le_mul_of_nonneg_left ?_ hτ.le)
      unfold Cδ
      have : (0 : ℚ) ≤ (W S) ^ 2 := by positivity
      nlinarith

end Hull.Cham.Lay
