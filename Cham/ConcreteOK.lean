import Cham.Concrete

/-!
# The concrete zero tiling satisfies `Tmpl.OK`

`β = γ = 1 / (100 (W + 1) (H + 1))`.
-/

namespace Hull.Cham.Lay

open Sig Finset

variable {S : Sys} {n : ℕ}

/-! ## Undesignated slopes -/

theorem Qp_pos : 0 < Qp S n := by unfold Qp; omega

theorem lamU_mem {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s) (hsW : s < W S) :
    3 < lamU S n r s ∧ lamU S n r s < 4 := by
  unfold lamU
  have hidx : 1 ≤ (r - 1) * (W S - 1) + s := by omega
  have hlt : (r - 1) * (W S - 1) + s < (H n - 1) * (W S - 1) + 1 := by
    have : (r - 1) * (W S - 1) + s ≤ (H n - 2) * (W S - 1) + (W S - 1) := by
      have : (r - 1) * (W S - 1) ≤ (H n - 2) * (W S - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have e : (H n - 2) * (W S - 1) + (W S - 1) = (H n - 1) * (W S - 1) := by
      have : H n - 1 = (H n - 2) + 1 := by omega
      rw [this, Nat.succ_mul]
    omega
  have h1 : (0 : ℚ) < (((r - 1) * (W S - 1) + s : ℕ) : ℚ) := by exact_mod_cast hidx
  have h2 : (((r - 1) * (W S - 1) + s : ℕ) : ℚ) < (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) := by
    exact_mod_cast hlt
  have h3 : (0 : ℚ) < (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) := by positivity
  constructor
  · have : 0 < (((r - 1) * (W S - 1) + s : ℕ) : ℚ) / (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) :=
      div_pos h1 h3
    linarith
  · have : (((r - 1) * (W S - 1) + s : ℕ) : ℚ) / (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) < 1 :=
      (div_lt_one h3).2 h2
    linarith

theorem lamU_inj {r s r' s' : ℕ} (hs : 1 ≤ s) (hsW : s < W S) (hs' : 1 ≤ s') (hsW' : s' < W S)
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (h : lamU S n r s = lamU S n r' s') : r = r' ∧ s = s' := by
  unfold lamU at h
  have h3 : (0 : ℚ) < (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) := by positivity
  have e : (((r - 1) * (W S - 1) + s : ℕ) : ℚ) = (((r' - 1) * (W S - 1) + s' : ℕ) : ℚ) := by
    have := add_left_cancel h
    rwa [div_left_inj' h3.ne'] at this
  have e' : (r - 1) * (W S - 1) + s = (r' - 1) * (W S - 1) + s' := by exact_mod_cast e
  -- digits in base `W - 1`
  have hW1 : 0 < W S - 1 := by omega
  have key : ∀ a b c d : ℕ, 1 ≤ b → b ≤ W S - 1 → 1 ≤ d → d ≤ W S - 1 →
      a * (W S - 1) + b = c * (W S - 1) + d → a = c := by
    intro a b c d hb1 hb2 hd1 hd2 hab
    rcases lt_trichotomy a c with hac | hac | hac
    · have : (a + 1) * (W S - 1) ≤ c * (W S - 1) := Nat.mul_le_mul_right _ hac
      rw [Nat.succ_mul] at this; omega
    · exact hac
    · have : (c + 1) * (W S - 1) ≤ a * (W S - 1) := Nat.mul_le_mul_right _ hac
      rw [Nat.succ_mul] at this; omega
  have := key _ _ _ _ hs (by omega) hs' (by omega) e'
  refine ⟨by omega, ?_⟩
  rw [this] at e'; omega

theorem int_lamU (r s : ℕ) : ∃ z : ℤ, (Dlam S n : ℚ) * lamU S n r s = z := by
  refine ⟨1760 * (nT S + 1) * (3 * Qp S n + ((r - 1) * (W S - 1) + s : ℕ)), ?_⟩
  rw [Dlam_eq]
  unfold lamU Qp
  have : (((H n - 1) * (W S - 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Undesignated junctions on the first lines. -/
theorem step_first (hW : WF S n) {r s : ℕ} (h : r = 1 ∨ s = 1) : step S r s = none := by
  rcases hs : step S r s with _ | st
  · rfl
  · obtain ⟨-, hr, -, hs3, -⟩ := step_spec hW hs
    exfalso; omega

/-- **The slopes of the zero tiling at internal junctions.** -/
theorem lam0_spec (hW : WF S n) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s)
    (hsW : s < W S) :
    0 < lam0 S n r s ∧ lam0 S n r s ≤ 18 ∧
      (lam0 S n r s = 1 / 4 ∨ lam0 S n r s = 1 / 2 ∨ lam0 S n r s = 1 ∨ 4 ≤ lam0 S n r s ∨
        (step S r s = none ∧ lam0 S n r s = lamU S n r s)) ∧
      ∃ z : ℤ, (Dlam S n : ℚ) * lam0 S n r s = z := by
  rcases hst : step S r s with _ | st
  · have e : lam0 S n r s = lamU S n r s := by unfold lam0; rw [hst]
    obtain ⟨h1, h2⟩ := lamU_mem hr hrH hs hsW
    rw [e]
    exact ⟨by linarith, by linarith, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), int_lamU r s⟩
  · have e : lam0 S n r s = st.lam0 := by unfold lam0; rw [hst]
    obtain ⟨-, -, -, -, -, hv, hz⟩ := step_spec hW hst
    rw [e]
    refine ⟨?_, ?_, ?_, hz⟩
    · rcases hv with e | e | e | e
      · rw [e]; norm_num
      · rw [e]; norm_num
      · rw [e]; norm_num
      · linarith [e.1]
    · rcases hv with e | e | e | e
      · rw [e]; norm_num
      · rw [e]; norm_num
      · rw [e]; norm_num
      · exact e.2
    · rcases hv with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e.1)))

/-! ## Ranks and sizes -/

theorem digit_inj {B a b c d : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ B) (hd1 : 1 ≤ d) (hd2 : d ≤ B)
    (h : a * B + b = c * B + d) : a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with hac | hac | hac
    · have : (a + 1) * B ≤ c * B := Nat.mul_le_mul_right _ hac
      rw [Nat.succ_mul] at this; omega
    · exact hac
    · have : (c + 1) * B ≤ a * B := Nat.mul_le_mul_right _ hac
      rw [Nat.succ_mul] at this; omega
  subst hac; exact ⟨rfl, by omega⟩

theorem rkL_le {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hsW : s < W S) :
    rkL S r s ≤ (H n - 1) * (W S - 1) := by
  unfold rkL
  have : (r - 1) * (W S - 1) ≤ (H n - 2) * (W S - 1) := Nat.mul_le_mul_right _ (by omega)
  have e : (H n - 2) * (W S - 1) + (W S - 1) = (H n - 1) * (W S - 1) := by
    have : H n - 1 = (H n - 2) + 1 := by unfold H; omega
    rw [this, Nat.succ_mul]
  omega

theorem rkX_inj (hW2 : 2 ≤ W S) : Set.InjOn (rkX S n) (Par (H n) (W S)) := by
  intro q hq q' hq' e
  rw [mem_coe, mem_par] at hq hq'
  obtain ⟨q1, q2⟩ := q
  obtain ⟨q1', q2'⟩ := q'
  simp only at hq hq' e ⊢
  unfold rkX at e
  simp only at e
  split_ifs at e with h1 h2 h2
  · subst h1; subst h2; rw [Prod.mk.injEq]; omega
  · have := rkL_le (S := S) (n := n) (show 1 ≤ q1' by omega) hq'.1 hq'.2.2; omega
  · have := rkL_le (S := S) (n := n) (show 1 ≤ q1 by omega) hq.1 hq.2.2; omega
  · unfold rkL at e
    obtain ⟨a, b⟩ := digit_inj (B := W S - 1) hq.2.1 (by omega) hq'.2.1 (by omega) e
    rw [Prod.mk.injEq]; omega

theorem rkY_inj (hW2 : 2 ≤ W S) : Set.InjOn (rkY S n) (Par (W S) (H n)) := by
  intro q hq q' hq' e
  rw [mem_coe, mem_par] at hq hq'
  obtain ⟨q1, q2⟩ := q
  obtain ⟨q1', q2'⟩ := q'
  simp only at hq hq' e ⊢
  unfold rkY at e
  simp only at e
  split_ifs at e with h1 h2 h2
  · subst h1; subst h2; rw [Prod.mk.injEq]; omega
  · have := rkL_le (S := S) (n := n) (show 1 ≤ q2' by omega) hq'.2.2 hq'.1; omega
  · have := rkL_le (S := S) (n := n) (show 1 ≤ q2 by omega) hq.2.2 hq.1; omega
  · unfold rkL at e
    obtain ⟨a, b⟩ := digit_inj (B := W S - 1) (show 1 ≤ q1 by omega) (by omega)
      (show 1 ≤ q1' by omega) (by omega) e
    rw [Prod.mk.injEq]; omega

theorem rkX_pos {q : ℕ × ℕ} (hq : q ∈ Par (H n) (W S)) : 1 ≤ rkX S n q := by
  rw [mem_par] at hq; unfold rkX rkL; split_ifs <;> omega

theorem rkY_pos {q : ℕ × ℕ} (hq : q ∈ Par (W S) (H n)) : 1 ≤ rkY S n q := by
  rw [mem_par] at hq; unfold rkY rkL; split_ifs <;> omega

theorem Dlam_pos : 0 < Dlam S n := by unfold Dlam; have := Qp_pos (S := S) (n := n); unfold Qp at this; positivity

theorem Nb_ge : (10 ^ 4 : ℚ) * ((W S + 1) * (H n + 1)) ≤ Nb S n := by
  unfold Nb
  have hD : (1 : ℚ) ≤ Dlam S n := by exact_mod_cast Dlam_pos
  have h1 : (1 : ℚ) ≤ ((W S : ℚ) + 1) * (H n + 1) := by
    have : (1 : ℚ) ≤ (W S : ℚ) + 1 := by linarith [(Nat.cast_nonneg (W S) : (0 : ℚ) ≤ _)]
    have : (1 : ℚ) ≤ (H n : ℚ) + 1 := by linarith [(Nat.cast_nonneg (H n) : (0 : ℚ) ≤ _)]
    nlinarith
  push_cast
  have : (10 ^ 4 : ℚ) * ((W S + 1) * (H n + 1)) ≤ 10 ^ 4 * ((W S + 1) * (H n + 1)) ^ 2 := by nlinarith
  nlinarith

theorem Nb_pos : (0 : ℚ) < Nb S n := by
  have := Nb_ge (S := S) (n := n); have : (0 : ℚ) < 10 ^ 4 * ((W S + 1) * (H n + 1)) := by positivity
  linarith

/-- `β = γ`. -/
def βq (S : Sys) (n : ℕ) : ℚ := 1 / (100 * ((W S + 1) * (H n + 1)))

theorem par_pos (k : ℕ) : 0 < par S n k := by unfold par; have := Nb_pos (S := S) (n := n); positivity

theorem par_le {k : ℕ} (hk : 1 ≤ k) : par S n k ≤ 1 / Nb S n := by
  unfold par
  have h0 : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  have h1 : 1 / (Nb S n : ℚ) ≤ 1 := by
    rw [div_le_one Nb_pos]; have := Nb_ge (S := S) (n := n)
    have : (1 : ℚ) ≤ 10 ^ 4 * ((W S + 1) * (H n + 1)) := by
      have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
      nlinarith
    linarith
  calc (1 / (Nb S n : ℚ)) ^ k ≤ (1 / (Nb S n : ℚ)) ^ 1 := pow_le_pow_of_le_one h0 h1 hk
    _ = _ := pow_one _

theorem inv_Nb_le (C : ℚ) (hC : 0 ≤ C) (hC2 : C ≤ 50) : C * (2 * (1 / Nb S n)) ≤ βq S n := by
  unfold βq
  have hN := Nb_ge (S := S) (n := n)
  have hp : (0 : ℚ) < (W S + 1) * (H n + 1) := by positivity
  have : C * (2 * (1 / (Nb S n : ℚ))) = 2 * C / Nb S n := by ring
  rw [this, div_le_div_iff₀ Nb_pos (by positivity)]
  nlinarith

/-! ## The zero tiling -/

/-- The concrete zero tiling. -/
noncomputable def tmpl (S : Sys) (n : ℕ) : Tmpl where
  W := W S
  H := H n
  X r s := (Xq S n r s : ℝ)
  Y r s := (Yq S n (lam0 S n) r s : ℝ)
  lam r s := (lam0 S n r s : ℝ)
  T := (Tb S n : ℝ)
  nA := n
  ar a := 3 * (a : ℕ) + 3
  aL a := (Lay.aL S n a : ℝ)
  aR a := (Lay.aR S n a : ℝ)
  nT := nT S
  tc j := triSeam S j
  g j := (gOf S j : ℝ)

theorem W_ge (hW : WF S n) : 13 ≤ W S := by
  unfold W nB blocks
  have : 1 ≤ S.lin.length := List.length_pos_iff.2 hW.lin_ne
  simp only [List.length_append, List.length_map]
  omega

theorem nearX_q (r s : ℕ) (hW2 : 2 ≤ W S) : |Xq S n r s - s| ≤ βq S n := by
  have e : Xq S n r s - s = ∑ q ∈ Par (H n) (W S),
      if q.2 = s ∧ q.1 ≤ r then aX q * (1 / (Nb S n : ℚ)) ^ rkX S n q else 0 := by
    unfold Xq par; ring
  rw [e]
  have hx : (1 : ℚ) / Nb S n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Nb_pos (by norm_num)]
    have := Nb_ge (S := S) (n := n)
    have : (1 : ℚ) ≤ (W S + 1) * (H n + 1) := by
      have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
      nlinarith
    nlinarith
  have hx0 : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  refine (abs_sum_le (rkX_inj hW2) (fun q hq => rkX_pos hq) hx0 hx (C := 1)
    (by norm_num) (fun q _ => by unfold aX; split_ifs <;> norm_num) _).trans ?_
  exact inv_Nb_le 1 (by norm_num) (by norm_num)

theorem lam0_abs (hW : WF S n) {q : ℕ × ℕ} (hq : q ∈ Par (W S) (H n)) :
    |aY (lam0 S n) q| ≤ 18 := by
  rw [mem_par] at hq
  unfold aY
  split_ifs with h
  · norm_num
  · obtain ⟨h1, h2, -⟩ := lam0_spec hW (r := q.2) (s := q.1) hq.2.1 hq.2.2 (by omega) hq.1
    rw [abs_neg, abs_of_pos h1]; exact h2

theorem nearY_q (hW : WF S n) (r s : ℕ) : |Yq S n (lam0 S n) r s - r| ≤ βq S n := by
  have hW2 : 2 ≤ W S := by have := W_ge hW; omega
  have e : Yq S n (lam0 S n) r s - r = ∑ q ∈ Par (W S) (H n),
      if q.2 = r ∧ q.1 ≤ s then aY (lam0 S n) q * (1 / (Nb S n : ℚ)) ^ rkY S n q else 0 := by
    unfold Yq par; ring
  rw [e]
  have hx : (1 : ℚ) / Nb S n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ Nb_pos (by norm_num)]
    have := Nb_ge (S := S) (n := n)
    have : (1 : ℚ) ≤ (W S + 1) * (H n + 1) := by
      have : (0 : ℚ) ≤ (W S : ℚ) * H n + W S + H n := by positivity
      nlinarith
    nlinarith
  have hx0 : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  refine (abs_sum_le (rkY_inj hW2) (fun q hq => rkY_pos hq) hx0 hx (C := 18)
    (by norm_num) (fun q hq => lam0_abs hW hq) _).trans ?_
  exact inv_Nb_le 18 (by norm_num) (by norm_num)

/-! ## The subset property -/

/-- From the subset property of one family of seams to cells. -/
theorem cells_line {D : Fin 2 → ℕ} (c : Fin 2) (hD : 1 ≤ D c) (v : ℕ → ℕ → ℝ)
    (hv : ∀ S' : Finset (ℕ × ℕ), (∀ p ∈ S', p.1 < D c.rev ∧ p.2 < D c) →
      ∑ p ∈ S', (v p.1 (p.2 + 1) - v p.1 p.2) = D c → ∃ r₀, ∀ p, p ∈ S' ↔ p.1 = r₀ ∧ p.2 < D c)
    (Sc : Finset (Cell D))
    (hsum : ∑ k ∈ Sc, (v (k c.rev) ((k c : ℕ) + 1) - v (k c.rev) (k c)) = D c) :
    ∃ m, Sc = Finset.univ.filter (fun k : Cell D => k c.rev = m) := by
  classical
  set φ : Cell D → ℕ × ℕ := fun k => ((k c.rev : ℕ), (k c : ℕ)) with hφdef
  have hφ : Function.Injective φ := by
    intro k k' h
    simp only [φ, Prod.mk.injEq] at h
    funext c'
    rcases eq_or_rev c c' with rfl | rfl
    · exact Fin.ext h.2
    · exact Fin.ext h.1
  set S' := Sc.image φ
  have hS' : ∀ p ∈ S', p.1 < D c.rev ∧ p.2 < D c := by
    intro p hp; obtain ⟨k, -, rfl⟩ := mem_image.1 hp; exact ⟨(k c.rev).isLt, (k c).isLt⟩
  have hsum' : ∑ p ∈ S', (v p.1 (p.2 + 1) - v p.1 p.2) = D c := by
    rw [sum_image (fun k _ k' _ h => hφ h)]; exact hsum
  obtain ⟨r₀, hr₀⟩ := hv S' hS' hsum'
  have hr₀D : r₀ < D c.rev := by
    have := (hr₀ (r₀, 0)).2 ⟨rfl, hD⟩
    exact (hS' _ this).1
  refine ⟨⟨r₀, hr₀D⟩, ?_⟩
  ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hk
    have := (hr₀ (φ k)).1 (mem_image_of_mem φ hk)
    exact Fin.ext this.1
  · intro hk
    have hmem : φ k ∈ S' := (hr₀ (φ k)).2 ⟨by simp [φ, hk], (k c).isLt⟩
    obtain ⟨k', hk', e⟩ := mem_image.1 hmem
    rwa [← hφ e]

theorem Nb_big :
    2 * (1 * (H n * W S + W S) + 1 * (H n * W S)) < Nb S n ∧
    2 * (Dlam S n * (W S * H n + H n) + 18 * Dlam S n * (W S * H n)) < Nb S n := by
  have hD := Dlam_pos (S := S) (n := n)
  have hN : 10 ^ 4 * Dlam S n * ((W S + 1) * (H n + 1)) ≤ Nb S n := by
    unfold Nb
    have : (W S + 1) * (H n + 1) ≤ ((W S + 1) * (H n + 1)) ^ 2 := by
      have : 1 ≤ (W S + 1) * (H n + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc 10 ^ 4 * Dlam S n * ((W S + 1) * (H n + 1))
        ≤ 10 ^ 4 * Dlam S n * ((W S + 1) * (H n + 1)) ^ 2 := Nat.mul_le_mul_left _ this
      _ = _ := rfl
  constructor <;> nlinarith

theorem aY_int (hW : WF S n) {q : ℕ × ℕ} (hq : q ∈ Par (W S) (H n)) :
    aY (lam0 S n) q ≠ 0 ∧
      ∃ z : ℤ, (Dlam S n : ℚ) * aY (lam0 S n) q = z ∧ |z| ≤ ((18 * Dlam S n : ℕ) : ℤ) := by
  rw [mem_par] at hq
  have hD : (0 : ℚ) < Dlam S n := Nat.cast_pos.2 Dlam_pos
  have hD' : (0 : ℤ) ≤ Dlam S n := Int.natCast_nonneg _
  unfold aY
  split_ifs with h0
  · refine ⟨one_ne_zero, Dlam S n, by rw [mul_one, Int.cast_natCast], ?_⟩
    rw [abs_of_nonneg hD', Nat.cast_mul]
    push_cast
    linarith
  · obtain ⟨h1, h2, -, z, hz⟩ := lam0_spec hW (r := q.2) (s := q.1) hq.2.1 hq.2.2 (by omega) hq.1
    refine ⟨neg_ne_zero.2 h1.ne', -z, by rw [mul_neg, hz, Int.cast_neg], ?_⟩
    have hz0 : (0 : ℚ) < z := by rw [← hz]; exact mul_pos hD h1
    have hz1 : (z : ℚ) ≤ 18 * Dlam S n := by rw [← hz]; nlinarith
    have hz0' : (0 : ℤ) < z := by exact_mod_cast hz0
    have hz1' : z ≤ 18 * (Dlam S n : ℤ) := by exact_mod_cast hz1
    rw [abs_neg, abs_of_pos hz0', Nat.cast_mul]
    push_cast
    exact hz1'

theorem tmpl_subset (hW : WF S n) : ∀ c (Sc : Finset (Cell (tmpl S n).D)),
    ∑ k ∈ Sc, ((tmpl S n).hi k c - (tmpl S n).lo k c) = (tmpl S n).D c →
      ∃ m, Sc = Finset.univ.filter (fun k : Cell (tmpl S n).D => k c.rev = m) := by
  have hW13 := W_ge hW
  have hW2 : 2 ≤ W S := by omega
  obtain ⟨hN1, hN2⟩ := Nb_big (S := S) (n := n)
  have hD0 : (tmpl S n).D 0 = W S := rfl
  have hD1 : (tmpl S n).D 1 = H n := rfl
  intro c Sc hsum
  fin_cases c
  · refine cells_line 0 (by show 1 ≤ W S; omega) (fun r j => (Xq S n r j : ℝ)) ?_ Sc hsum
    intro S' hS' hs'
    rw [show ((0 : Fin 2).rev) = 1 from rfl, hD0, hD1] at hS'
    rw [hD0] at hs'
    refine seam_subset (H n) (W S) (by omega) (fun x y => (aX (x, y) : ℝ))
      (fun x y => rkX S n (x, y)) (Nb S n) 1 1 one_pos (fun q _ => ?_) ?_ ?_ (by exact_mod_cast hN1)
      (fun r j => (Xq S n r j : ℝ)) ?_ S' hS' hs'
    · refine ⟨by unfold aX; split_ifs <;> norm_num, ?_⟩
      unfold aX; split_ifs
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨-1, by norm_num, by norm_num⟩
    · intro q hq q' hq' e; exact rkX_inj hW2 hq hq' e
    · intro q hq; exact rkX_pos hq
    · intro r j
      simp only [Xq, par, Rat.cast_add, Rat.cast_natCast, Rat.cast_sum]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
  · refine cells_line 1 (by show 1 ≤ H n; unfold H; omega) (fun s i => (Yq S n (lam0 S n) i s : ℝ))
      ?_ Sc hsum
    intro S' hS' hs'
    rw [show ((1 : Fin 2).rev) = 0 from rfl, hD0, hD1] at hS'
    rw [hD1] at hs'
    refine seam_subset (W S) (H n) (by unfold H; omega) (fun x y => (aY (lam0 S n) (x, y) : ℝ))
      (fun x y => rkY S n (x, y)) (Nb S n) (Dlam S n) (18 * Dlam S n) Dlam_pos
      (fun q hq => ?_) ?_ ?_ (by exact_mod_cast hN2)
      (fun s i => (Yq S n (lam0 S n) i s : ℝ)) ?_ S' hS' hs'
    · obtain ⟨h1, z, h2, h3⟩ := aY_int hW hq
      exact ⟨by exact_mod_cast h1, z, by exact_mod_cast h2, h3⟩
    · intro q hq q' hq' e; exact rkY_inj hW2 hq hq' e
    · intro q hq; exact rkY_pos hq
    · intro r j
      simp only [Yq, par, Rat.cast_add, Rat.cast_natCast, Rat.cast_sum]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      split_ifs <;> simp

/-! ## The remaining conditions, over `ℚ` -/

theorem nB_eq : nB S = S.lin.length + 4 * S.fs.length := by
  unfold nB blocks
  simp only [List.length_append, List.length_map, List.length_flatMap, List.length_cons,
    List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem lam0_none {r s : ℕ} (h : step S r s = none) : lam0 S n r s = lamU S n r s := by
  unfold lam0; rw [h]

theorem lam0_cases (hW : WF S n) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s)
    (hsW : s < W S) : lam0 S n r s ≤ 1 ∨ 3 < lam0 S n r s := by
  obtain ⟨-, -, hv, -⟩ := lam0_spec hW hr hrH hs hsW
  rcases hv with e | e | e | e | ⟨-, e⟩
  · left; rw [e]; norm_num
  · left; rw [e]; norm_num
  · left; rw [e]
  · right; linarith
  · right; rw [e]; exact (lamU_mem hr hrH hs hsW).1

theorem lam_first_q (hW : WF S n) {r s r' s' : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s)
    (hsW : s < W S) (hr' : 1 ≤ r') (hrH' : r' < H n) (hs' : 1 ≤ s') (hsW' : s' < W S)
    (h1 : r = 1 ∨ s = 1) (hne : (r, s) ≠ (r', s')) : lam0 S n r s ≠ lam0 S n r' s' := by
  rw [lam0_none (step_first hW h1)]
  obtain ⟨u1, u2⟩ := lamU_mem (S := S) (n := n) hr hrH hs hsW
  obtain ⟨-, -, hv, -⟩ := lam0_spec hW hr' hrH' hs' hsW'
  intro e
  rcases hv with e' | e' | e' | e' | ⟨-, e'⟩
  · rw [e'] at e; linarith
  · rw [e'] at e; linarith
  · rw [e'] at e; linarith
  · linarith
  · rw [e'] at e
    obtain ⟨a, b⟩ := lamU_inj hs hsW hs' hsW' hr hr' e
    exact hne (by rw [a, b])

theorem T_big_nat :
    (3 + W S * H n + 2 * n + nT S) * H n < 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 := by
  have hnT : nT S ≤ W S := by unfold nT W; rw [nB_eq]; omega
  have hn : n ≤ H n := by unfold H; omega
  have h1 : 3 + W S * H n + 2 * n + nT S ≤ 3 * ((W S + 1) * (H n + 1)) := by
    have : 2 * n ≤ 2 * H n := by omega
    nlinarith
  have h2 : H n ≤ (W S + 1) * (H n + 1) := by nlinarith
  calc (3 + W S * H n + 2 * n + nT S) * H n
      ≤ 3 * ((W S + 1) * (H n + 1)) * ((W S + 1) * (H n + 1)) := Nat.mul_le_mul h1 h2
    _ < 10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 := by
      have : 0 < (W S + 1) * (H n + 1) := by positivity
      nlinarith

theorem W_pos : (0 : ℚ) < W S := by exact_mod_cast (show 0 < W S by unfold W; omega)

theorem alpha_pos : 0 < alpha S := by unfold alpha; have := W_pos (S := S); positivity

theorem aL_mem (hW : WF S n) {a : ℕ} (ha : a < n) :
    alpha S / 2 ≤ aL S n a ∧ aL S n a < 3 * alpha S / 4 := by
  have hα := alpha_pos (S := S)
  have hn : (0 : ℚ) < n := by exact_mod_cast hW.n1
  have ha' : (a : ℚ) + 1 ≤ n := by exact_mod_cast ha
  unfold aL
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : (0 : ℚ) ≤ a := by positivity
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem aR_mem (hW : WF S n) {a : ℕ} (ha : a < n) :
    3 * alpha S / 4 ≤ aR S n a ∧ aR S n a < alpha S := by
  have hα := alpha_pos (S := S)
  have hn : (0 : ℚ) < n := by exact_mod_cast hW.n1
  have ha' : (a : ℚ) + 1 ≤ n := by exact_mod_cast ha
  unfold aR
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : (0 : ℚ) ≤ a := by positivity
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem alpha_le : alpha S ≤ 1 / 1000 := by
  unfold alpha
  have := W_pos (S := S)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (1 : ℚ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  nlinarith

theorem aL_inj' (hW : WF S n) {a b : ℕ} (h : aL S n a = aL S n b) : a = b := by
  have hα := alpha_pos (S := S)
  have hn : (0 : ℚ) < n := by exact_mod_cast hW.n1
  unfold aL at h
  rw [div_left_inj' (by positivity), mul_right_inj' hα.ne'] at h
  exact_mod_cast add_left_cancel h

theorem aR_inj' (hW : WF S n) {a b : ℕ} (h : aR S n a = aR S n b) : a = b := by
  have hα := alpha_pos (S := S)
  have hn : (0 : ℚ) < n := by exact_mod_cast hW.n1
  unfold aR at h
  rw [div_left_inj' (by positivity), mul_right_inj' hα.ne'] at h
  exact_mod_cast add_left_cancel h

theorem tri_lt {jt : ℕ} (h : jt < nT S) : triSeam S jt < W S := by
  unfold triSeam triBlock W nT at *
  rw [nB_eq]
  split_ifs <;> omega

theorem tri_sep {j j' : ℕ} (h : j ≠ j') :
    triSeam S j + 2 ≤ triSeam S j' ∨ triSeam S j' + 2 ≤ triSeam S j := by
  unfold triSeam triBlock
  split_ifs <;> omega

theorem gOf_inj {j j' : ℕ} (h : gOf S j = gOf S j') : j = j' := by
  unfold gOf at h
  have h' := add_left_cancel h
  rw [div_left_inj' (by positivity)] at h'
  exact_mod_cast add_right_cancel h'

theorem βq_pos : 0 < βq S n := by unfold βq; positivity

theorem βq_le (hW : WF S n) : βq S n ≤ 1 / 2000 := by
  unfold βq
  have hW13 : (13 : ℚ) ≤ W S := by exact_mod_cast W_ge hW
  have hH : (7 : ℚ) ≤ H n := by exact_mod_cast (show 7 ≤ H n by unfold H; have := hW.n1; omega)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem small_q : 20 * (((W S : ℚ) + 1) * ((H n : ℚ) + 1)) * (βq S n + βq S n) < 1 := by
  unfold βq
  have : (0 : ℚ) < ((W S : ℚ) + 1) * ((H n : ℚ) + 1) := by positivity
  field_simp
  norm_num

theorem lγ_q (hW : WF S n) {r s : ℕ} (hr : 1 ≤ r) (hrH : r < H n) (hs : 1 ≤ s) (hsW : s < W S) :
    par S n (rkL S r s) ≤ βq S n ∧ lam0 S n r s * par S n (rkL S r s) ≤ βq S n := by
  have hk : 1 ≤ rkL S r s := by unfold rkL; omega
  have hp := par_le (S := S) (n := n) hk
  have hp0 := par_pos (S := S) (n := n) (rkL S r s)
  have hN : (0 : ℚ) ≤ 1 / Nb S n := by have := Nb_pos (S := S) (n := n); positivity
  obtain ⟨hl0, hl1, -⟩ := lam0_spec hW hr hrH hs hsW
  have e1 := inv_Nb_le (S := S) (n := n) 1 (by norm_num) (by norm_num)
  have e18 := inv_Nb_le (S := S) (n := n) 18 (by norm_num) (by norm_num)
  constructor
  · nlinarith
  · nlinarith

/-! ## The template conditions -/

/-- **The concrete zero tiling satisfies `Tmpl.OK`** with `β = γ = 1 / (100 (W + 1) (H + 1))`. -/
theorem tmpl_OK (hW : WF S n) : (tmpl S n).OK (βq S n) (βq S n) := by
  have hW13 := W_ge hW
  have hW2 : 2 ≤ W S := by omega
  have hβ := βq_pos (S := S) (n := n)
  refine
    { W2 := hW2
      H3 := by show 3 ≤ H n; unfold H; omega
      X0 := fun r => by show ((Xq S n r 0 : ℚ) : ℝ) = 0; rw [Xq_zero]; simp
      XW := fun r => by show ((Xq S n r (W S) : ℚ) : ℝ) = (W S : ℝ); rw [Xq_W]; simp
      Y0 := fun s => by show ((Yq S n (lam0 S n) 0 s : ℚ) : ℝ) = 0; rw [Yq_zero]; simp
      YH := fun s => by show ((Yq S n (lam0 S n) (H n) s : ℚ) : ℝ) = (H n : ℝ); rw [Yq_H]; simp
      nearX := fun r s _ => by
        show |((Xq S n r s : ℚ) : ℝ) - (s : ℝ)| ≤ ((βq S n : ℚ) : ℝ)
        exact_mod_cast nearX_q r s hW2
      nearY := fun r s _ => by
        show |((Yq S n (lam0 S n) r s : ℚ) : ℝ) - (r : ℝ)| ≤ ((βq S n : ℚ) : ℝ)
        exact_mod_cast nearY_q hW r s
      β0 := by exact_mod_cast hβ.le
      γ0 := by exact_mod_cast hβ.le
      βγ := by
        have := βq_le hW
        have : βq S n + βq S n ≤ 1 / 1000 := by linarith
        have h := (Rat.cast_le (K := ℝ)).2 this
        push_cast at h
        exact h
      small := by
        show 20 * (((W S : ℝ) + 1) * ((H n : ℝ) + 1)) * (((βq S n : ℚ) : ℝ) + ((βq S n : ℚ) : ℝ)) < 1
        exact_mod_cast small_q
      stag := fun r s hr hrH hs hsW => by
        show (0 : ℝ) < ((Xq S n (r - 1) s : ℚ) : ℝ) - ((Xq S n r s : ℚ) : ℝ)
        have := Xq_step (S := S) (n := n) hr hrH hs hsW
        have h := par_pos (S := S) (n := n) (rkL S r s)
        rw [← this] at h
        exact_mod_cast sub_pos.1 h |> sub_pos.2
      stagY := fun r s hr hrH hs hsW => by
        show ((Yq S n (lam0 S n) r (s - 1) : ℚ) : ℝ) - ((Yq S n (lam0 S n) r s : ℚ) : ℝ) =
          ((lam0 S n r s : ℚ) : ℝ) * (((Xq S n (r - 1) s : ℚ) : ℝ) - ((Xq S n r s : ℚ) : ℝ))
        have h := Yq_step (S := S) (n := n) (lam0 S n) hr hrH hs hsW
        rw [← Xq_step hr hrH hs hsW] at h
        exact_mod_cast h
      lγ := fun r s hr hrH hs hsW => by
        show ((Xq S n (r - 1) s : ℚ) : ℝ) - ((Xq S n r s : ℚ) : ℝ) ≤ ((βq S n : ℚ) : ℝ) ∧
          ((lam0 S n r s : ℚ) : ℝ) * (((Xq S n (r - 1) s : ℚ) : ℝ) - ((Xq S n r s : ℚ) : ℝ)) ≤
            ((βq S n : ℚ) : ℝ)
        obtain ⟨h1, h2⟩ := lγ_q hW hr hrH hs hsW
        rw [← Xq_step hr hrH hs hsW] at h1 h2
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      lam_pos := fun r s hr hrH hs hsW => by
        show (0 : ℝ) < ((lam0 S n r s : ℚ) : ℝ)
        exact_mod_cast (lam0_spec hW hr hrH hs hsW).1
      lam_le := fun r s hr hrH hs hsW => by
        show ((lam0 S n r s : ℚ) : ℝ) ≤ 100
        have := (lam0_spec hW hr hrH hs hsW).2.1
        have : lam0 S n r s ≤ 100 := by linarith
        exact_mod_cast this
      lam_ne := fun r s hr hrH hs hsW => by
        show ((lam0 S n r s : ℚ) : ℝ) ≠ 1 / 5 ∧ ((lam0 S n r s : ℚ) : ℝ) ≠ 1 / 7
        obtain ⟨-, -, hv, -⟩ := lam0_spec hW hr hrH hs hsW
        have : lam0 S n r s ≠ 1 / 5 ∧ lam0 S n r s ≠ 1 / 7 := by
          rcases hv with e | e | e | e | ⟨-, e⟩
          · rw [e]; norm_num
          · rw [e]; norm_num
          · rw [e]; norm_num
          · constructor <;> intro e' <;> rw [e'] at e <;> norm_num at e
          · obtain ⟨u1, -⟩ := lamU_mem (S := S) (n := n) hr hrH hs hsW
            rw [e]; constructor <;> intro e' <;> rw [e'] at u1 <;> norm_num at u1
        have h1 := (Rat.cast_injective (α := ℝ)).ne this.1
        have h2 := (Rat.cast_injective (α := ℝ)).ne this.2
        push_cast at h1 h2
        exact ⟨h1, h2⟩
      lam_first := fun r s r' s' hr hrH hs hsW hr' hrH' hs' hsW' h1 hne => by
        show ((lam0 S n r s : ℚ) : ℝ) ≠ ((lam0 S n r' s' : ℚ) : ℝ)
        exact_mod_cast lam_first_q hW hr hrH hs hsW hr' hrH' hs' hsW' h1 hne
      T0 := by
        show (0 : ℝ) < ((Tb S n : ℚ) : ℝ)
        unfold Tb; positivity
      T_big := by
        show (3 + (W S : ℝ) * (H n : ℝ) + 2 * (n : ℝ) + (nT S : ℝ)) * (H n : ℝ) < ((Tb S n : ℚ) : ℝ)
        unfold Tb
        have := T_big_nat (S := S) (n := n)
        have h : (((3 + W S * H n + 2 * n + nT S) * H n : ℕ) : ℝ) <
            ((10 ^ 9 * ((W S + 1) * (H n + 1)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h ⊢
        linarith
      ar_ge := fun i => by show 1 ≤ 3 * (i : ℕ) + 3; omega
      ar_le := fun i => by
        show 3 * (i : ℕ) + 3 + 2 ≤ H n
        have : (i : ℕ) < n := i.isLt
        unfold H; omega
      ar_sep := fun i i' h => by
        show 3 * (i : ℕ) + 3 + 2 ≤ 3 * (i' : ℕ) + 3 ∨ 3 * (i' : ℕ) + 3 + 2 ≤ 3 * (i : ℕ) + 3
        have : (i : ℕ) ≠ i' := fun e => h (Fin.ext e)
        omega
      aL_pos := fun i => by
        show (0 : ℝ) < ((aL S n i : ℚ) : ℝ)
        have := (aL_mem hW i.isLt).1
        have := alpha_pos (S := S)
        have : 0 < aL S n i := by linarith
        exact_mod_cast this
      aR_pos := fun i => by
        show (0 : ℝ) < ((aR S n i : ℚ) : ℝ)
        have := (aR_mem hW i.isLt).1
        have := alpha_pos (S := S)
        have : 0 < aR S n i := by linarith
        exact_mod_cast this
      aL_le := fun i => by
        show ((aL S n i : ℚ) : ℝ) ≤ 1 / 1000
        have := (aL_mem hW i.isLt).2
        have := alpha_le (S := S)
        have := alpha_pos (S := S)
        have : aL S n i ≤ 1 / 1000 := by linarith
        have h := (Rat.cast_le (K := ℝ)).2 this
        push_cast at h
        exact h
      aR_le := fun i => by
        show ((aR S n i : ℚ) : ℝ) ≤ 1 / 1000
        have := (aR_mem hW i.isLt).2
        have := alpha_le (S := S)
        have : aR S n i ≤ 1 / 1000 := by linarith
        have h := (Rat.cast_le (K := ℝ)).2 this
        push_cast at h
        exact h
      aL_inj := fun i i' h => by
        have h' : aL S n i = aL S n i' := Rat.cast_injective (α := ℝ) h
        exact Fin.ext (aL_inj' hW h')
      aR_inj := fun i i' h => by
        have h' : aR S n i = aR S n i' := Rat.cast_injective (α := ℝ) h
        exact Fin.ext (aR_inj' hW h')
      aLR := fun i i' h => by
        have h' : aL S n i = aR S n i' := Rat.cast_injective (α := ℝ) h
        have := (aL_mem hW i.isLt).2
        have := (aR_mem hW i'.isLt).1
        linarith
      tc_ge := fun j => by show 1 ≤ triSeam S j; unfold triSeam; split_ifs <;> omega
      tc_lt := fun j => tri_lt j.isLt
      tc_sep := fun j j' h => tri_sep (fun e => h (Fin.ext e))
      g_gt := fun j => by
        show (1 : ℝ) < ((gOf S j : ℚ) : ℝ)
        exact_mod_cast gOf_gt (S := S) j
      g_lt := fun j => by
        show ((gOf S j : ℚ) : ℝ) < 6 / 5
        have h := (Rat.cast_lt (K := ℝ)).2 (gOf_lt j.isLt)
        push_cast at h
        exact h
      g_inj := fun j j' h => by
        have h' : gOf S j = gOf S j' := Rat.cast_injective (α := ℝ) h
        exact Fin.ext (gOf_inj h')
      g_lam := fun j r s hr hrH hs hsW => by
        show ((gOf S j : ℚ) : ℝ) ≠ ((lam0 S n r s : ℚ) : ℝ)
        have h1 := gOf_gt (S := S) j
        have h2 := gOf_lt j.isLt
        have : gOf S j ≠ lam0 S n r s := by
          rcases lam0_cases hW hr hrH hs hsW with e | e <;> intro e' <;> rw [← e'] at e <;> linarith
        exact_mod_cast this
      subset := tmpl_subset hW }

end Hull.Cham.Lay
