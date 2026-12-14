import Cham.AreaUp
import Cham.SysWF

/-!
# The constants of the area reduction

The output scale is `τ = par(Kτ) = N^{-Kτ}` with `N = Nb` and `Kτ = 1000 N²`, and the lock
precision is `E = N^{HW+1}`. Every condition of the soundness and completeness theorems is of the
form `τ ≤ N^{-A}` for an exponent `A ≤ 600 N² + 40`, or a condition on `E` alone.
-/

namespace Hull.Cham.Lay

open Sig MeasureTheory Metric

variable {S : Sys} {n : ℕ}

/-- The exponent of the output scale. -/
def Kτ (S : Sys) (n : ℕ) : ℕ := 1000 * Nb S n ^ 2

/-- **The output scale.** -/
def τo (S : Sys) (n : ℕ) : ℚ := par S n (Kτ S n)

/-- The lock precision. -/
def Eo (S : Sys) (n : ℕ) : ℕ := Nb S n ^ (H n * W S + 1)

/-! ## Natural bounds -/

theorem Km_ge : 10 ≤ Km S n ∧ W S + 1 ≤ Km S n ∧ H n + 1 ≤ Km S n := by
  have hW : 1 ≤ W S := by unfold W; omega
  have hH : 4 ≤ H n := by unfold H; omega
  unfold Km
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem Dlam_ge : 1760 * (nT S + 1) ≤ Dlam S n := by
  unfold Dlam
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem NbN_ge : 10 ^ 7 * Km S n ^ 2 ≤ Nb S n ∧ 10 ^ 7 * (nT S + 1) ≤ Nb S n := by
  have hD := Dlam_ge (S := S) (n := n)
  have hK : 1 ≤ Km S n ^ 2 := Nat.one_le_pow _ _ (by have := (Km_ge (S := S) (n := n)).1; omega)
  have e : Nb S n = 10 ^ 4 * Dlam S n * Km S n ^ 2 := rfl
  rw [e]
  constructor
  · calc 10 ^ 7 * Km S n ^ 2 ≤ 10 ^ 4 * (1760 * (nT S + 1)) * Km S n ^ 2 := by
          apply Nat.mul_le_mul_right; nlinarith
      _ ≤ 10 ^ 4 * Dlam S n * Km S n ^ 2 := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hD
  · calc 10 ^ 7 * (nT S + 1) ≤ 10 ^ 4 * (1760 * (nT S + 1)) * 1 := by nlinarith
      _ ≤ 10 ^ 4 * Dlam S n * Km S n ^ 2 := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hK

theorem NbN_big : 10 ^ 9 ≤ Nb S n ∧ Km S n ≤ Nb S n ∧ Dlam S n ≤ Nb S n := by
  obtain ⟨h1, -⟩ := NbN_ge (S := S) (n := n)
  obtain ⟨k1, -, -⟩ := Km_ge (S := S) (n := n)
  have hK : 100 ≤ Km S n ^ 2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have e : Nb S n = 10 ^ 4 * Dlam S n * Km S n ^ 2 := rfl
  rw [e]
  have : 1 ≤ 10 ^ 4 * Km S n ^ 2 := by nlinarith
  calc Dlam S n = Dlam S n * 1 := (mul_one _).symm
    _ ≤ Dlam S n * (10 ^ 4 * Km S n ^ 2) := Nat.mul_le_mul_left _ this
    _ = 10 ^ 4 * Dlam S n * Km S n ^ 2 := by ring

theorem NbN_pos : 0 < Nb S n := by have := (NbN_big (S := S) (n := n)).1; omega

theorem pw {a b : ℕ} (h : a ≤ b) : Nb S n ^ a ≤ Nb S n ^ b :=
  Nat.pow_le_pow_right NbN_pos h

theorem NP_le : 2 * NP S n + 1 ≤ Nb S n := by
  have hc := Tmpl.card_pc (τ := tmpl S n)
  have hc' : NP S n ≤ 3 + W S * H n + 2 * n + nT S := by
    have : (NP S n : ℝ) ≤ ((3 + W S * H n + 2 * n + nT S : ℕ) : ℝ) := by
      push_cast; exact hc
    exact_mod_cast this
  clear hc
  obtain ⟨h1, h2⟩ := NbN_ge (S := S) (n := n)
  obtain ⟨k1, k2, k3⟩ := Km_ge (S := S) (n := n)
  have hK : Km S n = (W S + 1) * (H n + 1) := rfl
  have hn : n ≤ H n := by unfold H; omega
  have hW1 : 1 ≤ W S := by unfold W; omega
  have hH4 : 4 ≤ H n := by unfold H; omega
  generalize NP S n = P at *
  generalize Nb S n = N at *
  generalize Km S n = K at *
  generalize W S = w at *
  generalize H n = h at *
  generalize nT S = t at *
  have a1 : w * h + 3 ≤ K := by rw [hK]; nlinarith
  have a2 : K ≤ K ^ 2 := by nlinarith
  linarith

theorem R₁_le : 2 * R₁ S n ≤ Nb S n ^ 2 := by
  obtain ⟨h1, -⟩ := NbN_ge (S := S) (n := n)
  obtain ⟨k1, k2, k3⟩ := Km_ge (S := S) (n := n)
  have e : R₁ S n = 10 ^ 9 * Km S n ^ 2 + W S + H n + 10 := rfl
  rw [e]
  generalize Nb S n = N at *
  generalize Km S n = K at *
  generalize W S = w at *
  generalize H n = h at *
  have a1 : 10 ^ 14 * (K ^ 2) ^ 2 ≤ N ^ 2 := by
    have := Nat.pow_le_pow_left h1 2
    calc 10 ^ 14 * (K ^ 2) ^ 2 = (10 ^ 7 * K ^ 2) ^ 2 := by ring
      _ ≤ N ^ 2 := this
  have a2 : K ≤ K ^ 2 := by nlinarith
  have a3 : K ^ 2 ≤ (K ^ 2) ^ 2 := by nlinarith
  linarith

theorem prod_le : ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1) ≤ Nb S n ^ Nb S n := by
  obtain ⟨-, h2⟩ := NbN_ge (S := S) (n := n)
  calc ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1)
      ≤ ∏ _j ∈ Finset.range (nT S), Nb S n := by
        apply Finset.prod_le_prod' ; intro j hj
        rw [Finset.mem_range] at hj; omega
    _ = Nb S n ^ nT S := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ Nb S n ^ Nb S n := pw (by omega)

theorem D₁_le : D₁ S n ≤ Nb S n ^ (2 * Nb S n + 5) := by
  obtain ⟨b1, b2, b3⟩ := NbN_big (S := S) (n := n)
  obtain ⟨h1, -⟩ := NbN_ge (S := S) (n := n)
  obtain ⟨k1, k2, k3⟩ := Km_ge (S := S) (n := n)
  have hp := prod_le (S := S) (n := n)
  have hn : n ≤ H n := by unfold H; omega
  have hm : 20 * n * 10 ^ 9 * W S ≤ Nb S n ^ 2 := by
    have : Nb S n ^ 2 ≥ (10 ^ 7 * Km S n ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have : n * W S ≤ Km S n ^ 2 := by nlinarith
    nlinarith
  have hk : Nb S n ^ Km S n ≤ Nb S n ^ Nb S n := pw b2
  have e : D₁ S n = 10 * (Dlam S n * Nb S n ^ Km S n) * (20 * n * 10 ^ 9 * W S) *
      ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1) := rfl
  rw [e]
  calc 10 * (Dlam S n * Nb S n ^ Km S n) * (20 * n * 10 ^ 9 * W S) *
        ∏ j ∈ Finset.range (nT S), (5 * (nT S + 1) + j + 1)
      ≤ Nb S n * (Nb S n * Nb S n ^ Nb S n) * Nb S n ^ 2 * Nb S n ^ Nb S n := by
        gcongr; omega
    _ = Nb S n ^ (2 * Nb S n + 4) := by ring
    _ ≤ Nb S n ^ (2 * Nb S n + 5) := pw (by omega)

theorem M₀_le : M₀ S n ≤ Nb S n ^ (4 * Nb S n + 12) := by
  have hD := D₁_le (S := S) (n := n)
  have hR := R₁_le (S := S) (n := n)
  have e : M₀ S n = D₁ S n ^ 2 * (2 * R₁ S n) := rfl
  rw [e]
  generalize D₁ S n = d at *
  generalize R₁ S n = R at *
  generalize Nb S n = N at *
  calc d ^ 2 * (2 * R) ≤ (N ^ (2 * N + 5)) ^ 2 * N ^ 2 := by gcongr
    _ = N ^ (4 * N + 12) := by ring

theorem iterBound_four (M : ℕ) : Atom.iterBound 4 M = 2 ^ 15 * M ^ 16 := by
  simp only [Atom.iterBound, Function.iterate_succ, Function.comp, Function.iterate_zero, id]
  ring

theorem Mt_le : Mt (Eo S n) (M₀ S n) ≤ Nb S n ^ (64 * Nb S n + 300) := by
  obtain ⟨b1, b2, -⟩ := NbN_big (S := S) (n := n)
  obtain ⟨k1, k2, k3⟩ := Km_ge (S := S) (n := n)
  have hM := M₀_le (S := S) (n := n)
  have hK : Km S n = (W S + 1) * (H n + 1) := rfl
  have hE : Eo S n = Nb S n ^ (H n * W S + 1) := rfl
  have hHW : H n * W S + 1 ≤ Nb S n := by
    have : H n * W S + 1 ≤ Km S n := by
      rw [hK]
      generalize W S = w at *
      generalize H n = h at *
      nlinarith
    omega
  unfold Mt
  rw [iterBound_four, hE]
  have hp := pw (S := S) (n := n) hHW
  generalize M₀ S n = M at *
  generalize H n * W S + 1 = e at *
  generalize Nb S n = N at *
  apply max_le
  · exact hp.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · have h4 : 4 ≤ N := by omega
    have h15 : 2 ^ 15 ≤ N := by omega
    calc 2 ^ 15 * (4 * M) ^ 16 ≤ N * (N * N ^ (4 * N + 12)) ^ 16 := by gcongr
      _ = N ^ (64 * N + 209) := by ring
      _ ≤ N ^ (64 * N + 300) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The inverse of `q₀`. -/
theorem q₀_inv_le : ((dim (NP S n)).factorial * Mt (Eo S n) (M₀ S n) ^ dim (NP S n) : ℕ) ≤
    Nb S n ^ (300 * Nb S n ^ 2) := by
  have hN := NP_le (S := S) (n := n)
  have hd : dim (NP S n) ≤ Nb S n := by unfold dim; omega
  have hMt := Mt_le (S := S) (n := n)
  obtain ⟨b1, -, -⟩ := NbN_big (S := S) (n := n)
  have hf : (dim (NP S n)).factorial ≤ Nb S n ^ Nb S n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hd _).trans (pw hd))
  generalize (dim (NP S n)).factorial = F at *
  generalize Mt (Eo S n) (M₀ S n) = M at *
  generalize dim (NP S n) = d at *
  generalize Nb S n = N at *
  have hN : 1 ≤ N := by omega
  calc F * M ^ d
      ≤ N ^ N * (N ^ (64 * N + 300)) ^ N := by
        gcongr
        exact Nat.one_le_pow _ _ (by omega)
    _ = N ^ (N + (64 * N + 300) * N) := by ring
    _ ≤ N ^ (300 * N ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

/-! ## More natural bounds -/

theorem N2_ge : 10 ^ 14 * Km S n ^ 4 ≤ Nb S n ^ 2 := by
  obtain ⟨h1, -⟩ := NbN_ge (S := S) (n := n)
  have := Nat.pow_le_pow_left h1 2
  generalize Nb S n = N at *
  generalize Km S n = K at *
  calc 10 ^ 14 * K ^ 4 = (10 ^ 7 * K ^ 2) ^ 2 := by ring
    _ ≤ N ^ 2 := this

theorem W_le_Km : W S ≤ Km S n := by have := (Km_ge (S := S) (n := n)).2.1; omega

/-- The products of `W` used below. -/
theorem Wb : 10 ^ 12 * W S ≤ Nb S n ^ 2 ∧ 100 * W S ^ 2 ≤ Nb S n ^ 2 ∧
    (10 ^ 10 * W S ^ 2 + W S ^ 3) * (10 ^ 11 * W S) ≤ Nb S n ^ 3 ∧
    4 * (10 ^ 10 * W S ^ 2 + W S ^ 3) ≤ Nb S n ^ 2 ∧ 10 ^ 11 * W S ≤ Nb S n ^ 2 := by
  have h2 := N2_ge (S := S) (n := n)
  have hw := W_le_Km (S := S) (n := n)
  obtain ⟨k1, -, -⟩ := Km_ge (S := S) (n := n)
  obtain ⟨h1, -⟩ := NbN_ge (S := S) (n := n)
  have h3 : 10 ^ 21 * Km S n ^ 6 ≤ Nb S n ^ 3 := by
    have := Nat.pow_le_pow_left h1 3
    calc 10 ^ 21 * Km S n ^ 6 = (10 ^ 7 * Km S n ^ 2) ^ 3 := by ring
      _ ≤ Nb S n ^ 3 := this
  generalize Nb S n = N at *
  generalize Km S n = K at *
  generalize W S = w at *
  have a1 : w ≤ K ^ 4 := by
    calc w ≤ K := hw
      _ ≤ K ^ 4 := Nat.le_self_pow (by norm_num) _
  have a2 : w ^ 2 ≤ K ^ 4 := by
    calc w ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hw 2
      _ ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a3 : w ^ 3 ≤ K ^ 4 := by
    calc w ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hw 3
      _ ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have a4 : w ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hw 4
  have a5 : 100 * K ^ 4 ≤ K ^ 6 := by
    have : 100 ≤ K ^ 2 := by nlinarith
    calc 100 * K ^ 4 ≤ K ^ 2 * K ^ 4 := Nat.mul_le_mul_right _ this
      _ = K ^ 6 := by ring
  refine ⟨by linarith, by linarith, ?_, by nlinarith, by linarith⟩
  have : (10 ^ 10 * w ^ 2 + w ^ 3) * (10 ^ 11 * w) = 10 ^ 21 * w ^ 3 + 10 ^ 11 * w ^ 4 := by ring
  rw [this]
  nlinarith

/-! ## The conditions in the reals -/

theorem Nr_ge : (10 : ℝ) ^ 9 ≤ Nb S n := by exact_mod_cast (NbN_big (S := S) (n := n)).1

theorem τo_eq : (τo S n : ℝ) = 1 / (Nb S n : ℝ) ^ Kτ S n := by
  unfold τo par; push_cast; rw [div_pow, one_pow]

theorem τo_pos : 0 < τo S n := by
  unfold τo par
  have : (0 : ℚ) < Nb S n := by exact_mod_cast NbN_pos
  positivity

/-- `τ X ≤ 1/N` for `X ≤ N^a` with `a < Kτ`. -/
theorem τo_small {X : ℝ} {a : ℕ} (hX : X ≤ (Nb S n : ℝ) ^ a) (ha : a + 1 ≤ Kτ S n) :
    (τo S n : ℝ) * X ≤ 1 / Nb S n := by
  have hN : (1 : ℝ) ≤ Nb S n := by have := Nr_ge (S := S) (n := n); linarith
  have hN0 : (0 : ℝ) < Nb S n := by linarith
  rw [τo_eq]
  generalize Kτ S n = K at *
  generalize (Nb S n : ℝ) = N at *
  calc 1 / N ^ K * X ≤ 1 / N ^ K * N ^ a := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = 1 / N * (N ^ (a + 1) / N ^ K) := by field_simp; ring
    _ ≤ 1 / N * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hN ha
    _ = 1 / N := mul_one _

theorem τo_small' {X : ℝ} {a : ℕ} (hX : X ≤ (Nb S n : ℝ) ^ a) (ha : a + 1 ≤ Kτ S n) :
    (τo S n : ℝ) * X < 1 := by
  have := τo_small hX ha
  have hN : (10 : ℝ) ^ 9 ≤ Nb S n := Nr_ge
  have : 1 / (Nb S n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  linarith

theorem Kτ_ge {a : ℕ} (ha : a ≤ 600 * Nb S n ^ 2 + 40) : a + 1 ≤ Kτ S n := by
  have := (NbN_big (S := S) (n := n)).1
  unfold Kτ
  have : 100 ≤ Nb S n ^ 2 := by nlinarith
  omega

theorem Kτ_ge' {a : ℕ} (ha : a ≤ Nb S n + 1) : a + 1 ≤ Kτ S n := by
  have := (NbN_big (S := S) (n := n)).1
  apply Kτ_ge
  have : Nb S n ≤ Nb S n ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-! ## The lock quantities -/

theorem Aof_nonneg (hW : WF S n) : 0 ≤ Aof (Kz hW) :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem Aof_le (hW : WF S n) : Aof (Kz hW) ≤ (NP S n : ℝ) * (2 * (R₁ S n : ℝ)) ^ 2 := by
  unfold Aof
  have key : ∀ i, (volume (Kset (Kz hW) i)).toReal ≤ (2 * (R₁ S n : ℝ)) ^ 2 := by
    intro i
    rw [kset_Kz]
    have hsub := tmpl_sub_ball hW (eP S n i)
    have hv : volume (closedBall (0 : P) (R₁ S n : ℝ)) =
        ENNReal.ofReal ((2 * (R₁ S n : ℝ)) ^ 2) := by
      rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
    have h1 := measure_mono (μ := volume) hsub
    rw [hv] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  calc ∑ i, (volume (Kset (Kz hW) i)).toReal ≤ ∑ _i : Fin (NP S n), (2 * (R₁ S n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ => key i
    _ = (NP S n : ℝ) * (2 * (R₁ S n : ℝ)) ^ 2 := by simp

theorem rq_eq : (rq S : ℝ) = 1 / (10 ^ 11 * W S) := by unfold rq alpha; push_cast; ring

/-- The real facts on `N`. -/
theorem Nr_facts : 2 * (R₁ S n : ℝ) ≤ (Nb S n : ℝ) ^ 2 ∧ 2 * (NP S n : ℝ) + 1 ≤ Nb S n ∧
    (10 : ℝ) ^ 11 * W S ≤ (Nb S n : ℝ) ^ 2 ∧ (1 : ℝ) ≤ W S ∧ (10 : ℝ) ^ 9 ≤ Nb S n := by
  obtain ⟨-, -, -, -, hw⟩ := Wb (S := S) (n := n)
  refine ⟨by exact_mod_cast R₁_le, by exact_mod_cast NP_le, by exact_mod_cast hw,
    by exact_mod_cast (show 1 ≤ W S by unfold W; omega), Nr_ge⟩

theorem Dl_le (hW : WF S n) :
    0 ≤ Dl (Kz hW) (rq S) (R₁ S n) ∧ Dl (Kz hW) (rq S) (R₁ S n) ≤ (Nb S n : ℝ) ^ 8 := by
  have hA := Aof_le hW
  have hA0 := Aof_nonneg hW
  obtain ⟨hR, hP, hw, hw1, hN⟩ := Nr_facts (S := S) (n := n)
  have hR0 : (0 : ℝ) ≤ R₁ S n := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ NP S n := Nat.cast_nonneg _
  unfold Dl Cham.Tb
  rw [rq_eq]
  generalize Aof (Kz hW) = A at *
  generalize (R₁ S n : ℝ) = R at *
  generalize (NP S n : ℝ) = p at *
  generalize (W S : ℝ) = w at *
  generalize (Nb S n : ℝ) = N at *
  rw [show (A + 1) / (2 * (1 / (10 ^ 11 * w))) = (A + 1) * (10 ^ 11 * w) / 2 by
    field_simp]
  have n1 : (1 : ℝ) ≤ N := by linarith
  have e1 : A ≤ N ^ 5 := by
    calc A ≤ p * (2 * R) ^ 2 := hA
      _ ≤ N * (N ^ 2) ^ 2 := by gcongr; nlinarith
      _ = N ^ 5 := by ring
  have e2 : (A + 1) * (10 ^ 11 * w) ≤ (N ^ 5 + 1) * N ^ 2 :=
    mul_le_mul (by linarith) hw (by positivity) (by positivity)
  have p27 : N ^ 2 ≤ N ^ 7 := pow_le_pow_right₀ n1 (by norm_num)
  have p17 : 1 ≤ N ^ 7 := one_le_pow₀ n1
  have p78 : 10 * N ^ 7 ≤ N ^ 8 := by
    have : N ^ 8 = N * N ^ 7 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e3 : (N ^ 5 + 1) * N ^ 2 ≤ 2 * N ^ 7 := by nlinarith
  constructor
  · positivity
  · nlinarith

theorem C0_le :
    0 ≤ C0 (NP S n) (rq S) (R₁ S n) ∧ C0 (NP S n) (rq S) (R₁ S n) ≤ (Nb S n : ℝ) ^ 9 := by
  obtain ⟨hR, hP, hw, hw1, hN⟩ := Nr_facts (S := S) (n := n)
  have hR0 : (0 : ℝ) ≤ R₁ S n := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ NP S n := Nat.cast_nonneg _
  unfold C0
  rw [rq_eq]
  generalize (R₁ S n : ℝ) = R at *
  generalize (NP S n : ℝ) = p at *
  generalize (W S : ℝ) = w at *
  generalize (Nb S n : ℝ) = N at *
  rw [show 12 * p * (R + 1) ^ 2 / (1 / (10 ^ 11 * w)) = 12 * p * (R + 1) ^ 2 * (10 ^ 11 * w) by
    field_simp]
  have n1 : (1 : ℝ) ≤ N := by linarith
  have e1 : R + 1 ≤ N ^ 2 := by nlinarith
  have e2 : 12 * p * (R + 1) ^ 2 * (10 ^ 11 * w) ≤ 12 * N * (N ^ 2) ^ 2 * N ^ 2 := by
    gcongr; nlinarith
  have p79 : 13 * N ^ 7 ≤ N ^ 9 := by
    have : N ^ 9 = N ^ 2 * N ^ 7 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have p17 : 1 ≤ N ^ 7 := one_le_pow₀ n1
  constructor
  · positivity
  · have : 12 * N * (N ^ 2) ^ 2 * N ^ 2 = 12 * N ^ 7 := by ring
    linarith

/-! ## The conditions -/

theorem one_div_N_le : 1 / (Nb S n : ℝ) ≤ 1 / 10 ^ 9 := by
  have := Nr_ge (S := S) (n := n)
  exact one_div_le_one_div_of_le (by positivity) this

theorem τo_le_κ : τo S n ≤ κ S := by
  obtain ⟨h12, -, -, -, -⟩ := Wb (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  have h := τo_small (S := S) (n := n) (X := ((10 ^ 12 * W S : ℕ) : ℝ)) (a := 2)
    (by exact_mod_cast h12) (Kτ_ge' (by omega))
  have hN := one_div_N_le (S := S) (n := n)
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  push_cast at h
  have : (τo S n : ℝ) ≤ κ S := by
    unfold κ alpha
    push_cast
    rw [show (1 : ℝ) / (10 ^ 9 * W S) / 1000 = 1 / (10 ^ 12 * W S) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  exact_mod_cast this

theorem τo_Sm : Sm S (τo S n) (τo S n) :=
  ⟨τo_pos.le, τo_le_κ, τo_pos.le, τo_le_κ⟩

theorem τo_hh : (τo S n : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100 := by
  obtain ⟨-, h100, -, -, -⟩ := Wb (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  have h := τo_small (S := S) (n := n) (X := ((100 * W S ^ 2 : ℕ) : ℝ)) (a := 2)
    (by exact_mod_cast h100) (Kτ_ge' (by omega))
  have hN := one_div_N_le (S := S) (n := n)
  push_cast at h
  linarith

theorem rkL_HW {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < H n) (h4 : s < W S) : rkL S r s ≤ H n * W S := by
  unfold rkL
  have a : (r - 1) * (W S - 1) ≤ (r - 1) * W S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have b : (r - 1) * W S + W S = r * W S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
  have c : r * W S ≤ H n * W S := Nat.mul_le_mul_right _ h2.le
  omega

theorem HW_le : H n * W S + 1 ≤ Nb S n := by
  obtain ⟨k1, k2, k3⟩ := Km_ge (S := S) (n := n)
  obtain ⟨-, b2, -⟩ := NbN_big (S := S) (n := n)
  have hK : Km S n = (W S + 1) * (H n + 1) := rfl
  have : H n * W S + 1 ≤ Km S n := by
    rw [hK]
    generalize W S = w at *
    generalize H n = h at *
    nlinarith
  omega

theorem par_eq (k : ℕ) : (par S n k : ℝ) = 1 / (Nb S n : ℝ) ^ k := by
  unfold par; push_cast; rw [div_pow, one_pow]

theorem τo_par {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < H n) (h4 : s < W S) :
    16 * (τo S n : ℝ) ^ 2 ≤ (par S n (rkL S r s) : ℝ) := by
  have hk := rkL_HW h1 h2 h4
  have hHW := HW_le (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  have ht0 : (0 : ℝ) ≤ τo S n := by exact_mod_cast τo_pos.le
  have hN9 := Nr_ge (S := S) (n := n)
  have hhh := τo_hh (S := S) (n := n)
  have hW1 : (1 : ℝ) ≤ (W S : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ W S by unfold W; omega))
  rw [par_eq]
  generalize rkL S r s = k at *
  have hX : ((16 * Nb S n ^ k : ℕ) : ℝ) ≤ (Nb S n : ℝ) ^ (k + 1) := by
    have : 16 * Nb S n ^ k ≤ Nb S n ^ (k + 1) := by
      have h16 : 16 ≤ Nb S n := by omega
      generalize Nb S n = N at *
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h16
    exact_mod_cast this
  have h := τo_small hX (Kτ_ge' (by omega))
  push_cast at h
  clear hX hk hHW hb
  generalize (W S : ℝ) ^ 2 = w2 at *
  generalize (Nb S n : ℝ) = N at *
  generalize (τo S n : ℝ) = t at *
  have hN0 : 0 < N := by linarith
  have hp : 0 < N ^ k := pow_pos hN0 k
  have ht1 : t ≤ 1 := by nlinarith
  have h1N : 1 / N ≤ 1 := by rw [div_le_one hN0]; linarith
  rw [le_div_iff₀ hp]
  have : t ^ 2 * N ^ k ≤ t * N ^ k := by
    rw [sq, mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg ht0 hp.le) ht1
  nlinarith

theorem ρq_eq : (ρq S (τo S n) : ℝ) = (τo S n : ℝ) * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) := by
  unfold ρq Cδ; push_cast; ring

theorem τo_ρr : (ρq S (τo S n) : ℝ) ≤ (rq S : ℝ) := by
  obtain ⟨-, -, h3, -, -⟩ := Wb (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  have h := τo_small (S := S) (n := n)
    (X := (((10 ^ 10 * W S ^ 2 + W S ^ 3) * (10 ^ 11 * W S) : ℕ) : ℝ)) (a := 3)
    (by exact_mod_cast h3) (Kτ_ge' (by omega))
  have hN := one_div_N_le (S := S) (n := n)
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  push_cast at h
  rw [ρq_eq, rq_eq, le_div_iff₀ (by positivity)]
  calc (τo S n : ℝ) * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) * (10 ^ 11 * W S)
      = (τo S n : ℝ) * ((10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) * (10 ^ 11 * W S)) := by ring
    _ ≤ 1 := by linarith

/-- The inverse of `q₀` as a natural number. -/
noncomputable def Qn (S : Sys) (n : ℕ) : ℕ := (dim (NP S n)).factorial * Mt (Eo S n) (M₀ S n) ^ dim (NP S n)

theorem q₀_eq : q₀ (NP S n) (Eo S n) (M₀ S n) = 1 / (Qn S n : ℝ) := by
  unfold q₀ Qn; push_cast; rfl

theorem Qn_pos : 0 < Qn S n := by
  have hM : 0 < Mt (Eo S n) (M₀ S n) :=
    lt_of_lt_of_le (pow_pos NbN_pos _) (le_max_left (Eo S n) _)
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos hM _)

theorem Qn_le : Qn S n ≤ Nb S n ^ (300 * Nb S n ^ 2) := q₀_inv_le

theorem τo_ρq : 4 * (ρq S (τo S n) : ℝ) < q₀ (NP S n) (Eo S n) (M₀ S n) := by
  obtain ⟨-, -, -, h4, -⟩ := Wb (S := S) (n := n)
  have hq := Qn_le (S := S) (n := n)
  have hpos := Qn_pos (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  rw [q₀_eq, ρq_eq]
  have hKt := Kτ_ge (S := S) (n := n) (a := 2 + 300 * Nb S n ^ 2) (by omega)
  generalize Qn S n = Q at *
  have hX : (((4 * (10 ^ 10 * W S ^ 2 + W S ^ 3)) * Q : ℕ) : ℝ) ≤
      (Nb S n : ℝ) ^ (2 + 300 * Nb S n ^ 2) := by
    have : (4 * (10 ^ 10 * W S ^ 2 + W S ^ 3)) * Q ≤ Nb S n ^ 2 * Nb S n ^ (300 * Nb S n ^ 2) :=
      Nat.mul_le_mul h4 hq
    rw [← pow_add] at this
    exact_mod_cast this
  have hX' : 4 * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) * (Q : ℝ) ≤
      (Nb S n : ℝ) ^ (2 + 300 * Nb S n ^ 2) := by exact_mod_cast hX
  have h := τo_small' hX' hKt
  rw [lt_div_iff₀ (by exact_mod_cast hpos)]
  calc 4 * ((τo S n : ℝ) * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3)) * (Q : ℝ)
      = (τo S n : ℝ) * (4 * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) * Q) := by ring
    _ < 1 := h

theorem prodBound {N D C c Q w : ℝ} {k : ℕ} (hN : 4 ≤ N) (d0 : 0 ≤ D) (d1 : D ≤ N ^ 8)
    (c0 : 0 ≤ C) (c1 : C ≤ N ^ 9) (hc0 : 0 ≤ c) (hc : c ≤ N ^ 2) (hQ0 : 0 ≤ Q) (hQ : Q ≤ N ^ k)
    (hw0 : 0 ≤ w) (hw : w ≤ N ^ 2) :
    4 * D ^ 2 * C * c * Q ^ 2 * w ^ 2 ≤ N ^ (2 * k + 32) := by
  have hN0 : 0 ≤ N := by linarith
  have e1 : D ^ 2 ≤ (N ^ 8) ^ 2 := pow_le_pow_left₀ d0 d1 2
  have e2 : Q ^ 2 ≤ (N ^ k) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
  have e3 : w ^ 2 ≤ (N ^ 2) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have p8 : 0 ≤ (N ^ 8) ^ 2 := by positivity
  have pk : 0 ≤ (N ^ k) ^ 2 := by positivity
  have f1 : 4 * D ^ 2 ≤ N * (N ^ 8) ^ 2 := mul_le_mul hN e1 (by positivity) hN0
  have g1 : 0 ≤ N * (N ^ 8) ^ 2 := mul_nonneg hN0 p8
  have f2 : 4 * D ^ 2 * C ≤ N * (N ^ 8) ^ 2 * N ^ 9 := mul_le_mul f1 c1 c0 g1
  have g2 : 0 ≤ N * (N ^ 8) ^ 2 * N ^ 9 := mul_nonneg g1 (pow_nonneg hN0 9)
  have f3 : 4 * D ^ 2 * C * c ≤ N * (N ^ 8) ^ 2 * N ^ 9 * N ^ 2 := mul_le_mul f2 hc hc0 g2
  have g3 : 0 ≤ N * (N ^ 8) ^ 2 * N ^ 9 * N ^ 2 := mul_nonneg g2 (pow_nonneg hN0 2)
  have f4 : 4 * D ^ 2 * C * c * Q ^ 2 ≤ N * (N ^ 8) ^ 2 * N ^ 9 * N ^ 2 * (N ^ k) ^ 2 :=
    mul_le_mul f3 e2 (by positivity) g3
  have g4 : 0 ≤ N * (N ^ 8) ^ 2 * N ^ 9 * N ^ 2 * (N ^ k) ^ 2 := mul_nonneg g3 pk
  have f5 : 4 * D ^ 2 * C * c * Q ^ 2 * w ^ 2 ≤
      N * (N ^ 8) ^ 2 * N ^ 9 * N ^ 2 * (N ^ k) ^ 2 * (N ^ 2) ^ 2 :=
    mul_le_mul f4 e3 (by positivity) g4
  calc _ ≤ _ := f5
    _ = N ^ (2 * k + 32) := by ring

theorem τo_ρC (hW : WF S n) :
    4 * Dl (Kz hW) (rq S) (R₁ S n) ^ 2 * C0 (NP S n) (rq S) (R₁ S n) * (ρq S (τo S n) : ℝ) <
      q₀ (NP S n) (Eo S n) (M₀ S n) ^ 2 * (rq S : ℝ) ^ 2 := by
  have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
  have hcz : (0 : ℝ) ≤ 10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3 := by positivity
  have hw0 : (0 : ℝ) ≤ 10 ^ 11 * W S := by positivity
  have hwp : (0 : ℝ) < 10 ^ 11 * W S := by positivity
  have hQ0 : (0 : ℝ) < (Qn S n : ℝ) := by exact_mod_cast Qn_pos
  obtain ⟨-, -, -, h4, h11⟩ := Wb (S := S) (n := n)
  have hq := Qn_le (S := S) (n := n)
  have hb := (NbN_big (S := S) (n := n)).1
  obtain ⟨d0, d1⟩ := Dl_le hW
  obtain ⟨c0, c1⟩ := C0_le (S := S) (n := n)
  have hKt := Kτ_ge (S := S) (n := n) (a := 2 * (300 * Nb S n ^ 2) + 32) (by omega)
  have hcN : 4 * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) ≤ (Nb S n : ℝ) ^ 2 := by
    exact_mod_cast h4
  have hw : (10 : ℝ) ^ 11 * W S ≤ (Nb S n : ℝ) ^ 2 := by exact_mod_cast h11
  have hN4 : (4 : ℝ) ≤ Nb S n := by have := Nr_ge (S := S) (n := n); linarith
  have hQ : ((Qn S n : ℕ) : ℝ) ≤ (Nb S n : ℝ) ^ (300 * Nb S n ^ 2) := by exact_mod_cast hq
  have hX := prodBound hN4 d0 d1 c0 c1 hcz (by linarith) hQ0.le hQ hw0 hw
  have h := τo_small' hX hKt
  generalize Dl (Kz hW) (rq S : ℝ) (R₁ S n) = D at *
  generalize C0 (NP S n) (rq S : ℝ) (R₁ S n) = C at *
  rw [q₀_eq, ρq_eq, rq_eq, div_pow, div_pow, one_pow, one_div_mul_one_div,
    lt_div_iff₀ (mul_pos (pow_pos hQ0 2) (pow_pos hwp 2))]
  calc 4 * D ^ 2 * C * ((τo S n : ℝ) * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3)) *
        ((Qn S n : ℝ) ^ 2 * (10 ^ 11 * (W S : ℝ)) ^ 2)
      = (τo S n : ℝ) * (4 * D ^ 2 * C * (10 ^ 10 * (W S : ℝ) ^ 2 + (W S : ℝ) ^ 3) *
        (Qn S n : ℝ) ^ 2 * (10 ^ 11 * (W S : ℝ)) ^ 2) := by ring
    _ < 1 := h

/-! ## The conditions on `E` -/

theorem Eo_ge : (Nb S n : ℝ) ^ 2 ≤ (Eo S n : ℝ) := by
  have hH := H_pos (n := n)
  have hW := W_posN (S := S)
  have h2 : 2 ≤ H n * W S + 1 := by
    have : 1 ≤ H n * W S := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have : Nb S n ^ 2 ≤ Eo S n := pw h2
  exact_mod_cast this

theorem Eo_pos : 0 < Eo S n := pow_pos NbN_pos _

theorem Eo_inv : 1 / (Eo S n : ℝ) ≤ 1 / 10 ^ 18 := by
  have h := Eo_ge (S := S) (n := n)
  have hN := Nr_ge (S := S) (n := n)
  have : (10 : ℝ) ^ 18 ≤ Eo S n := by
    calc (10 : ℝ) ^ 18 = ((10 : ℝ) ^ 9) ^ 2 := by norm_num
      _ ≤ (Nb S n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hN 2
      _ ≤ _ := h
  exact one_div_le_one_div_of_le (by positivity) this

theorem Eo_δ : 6 * (1 / (Eo S n : ℝ)) < 1 / 2000 := by
  have := Eo_inv (S := S) (n := n); linarith

theorem Eo_1 : 1 / (Eo S n : ℝ) ≤ 1 / 100 := by
  have := Eo_inv (S := S) (n := n); linarith

theorem Eo_p {r s : ℕ} (h1 : 1 ≤ r) (h2 : r < H n) (h4 : s < W S) :
    120 * (1 / (Eo S n : ℝ)) < par S n (rkL S r s) := by
  have hk := rkL_HW h1 h2 h4
  have hb := (NbN_big (S := S) (n := n)).1
  rw [par_eq]
  have hE : (Eo S n : ℝ) = (Nb S n : ℝ) ^ (H n * W S + 1) := by unfold Eo; push_cast; rfl
  rw [hE]
  have hN : (10 : ℝ) ^ 9 ≤ Nb S n := Nr_ge
  generalize rkL S r s = k at *
  generalize H n * W S = m at *
  generalize (Nb S n : ℝ) = N at *
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hkm : N ^ k ≤ N ^ m := pow_le_pow_right₀ hN1 hk
  have hpk : 0 < N ^ k := pow_pos hN0 k
  rw [mul_one_div, div_lt_div_iff₀ (pow_pos hN0 _) hpk, pow_succ, one_mul]
  calc 120 * N ^ k < N * N ^ k := mul_lt_mul_of_pos_right (by linarith) hpk
    _ ≤ N ^ m * N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hkm hN0.le

theorem Eo_a (hW : WF S n) {i : ℕ} (hi : i < n) :
    2400 * (1 / (Eo S n : ℝ)) < aL S n i ∧ 2400 * (1 / (Eo S n : ℝ)) < aR S n i := by
  obtain ⟨l1, -⟩ := aL_mem hW hi
  obtain ⟨r1, -⟩ := aR_mem hW hi
  have hα := alpha_pos (S := S)
  have l1' : alpha S / 2 ≤ aR S n i := by linarith
  have hl : ((alpha S / 2 : ℚ) : ℝ) ≤ aL S n i := by exact_mod_cast l1
  have hr : ((alpha S / 2 : ℚ) : ℝ) ≤ aR S n i := by exact_mod_cast l1'
  have key : 2400 * (1 / (Eo S n : ℝ)) < ((alpha S / 2 : ℚ) : ℝ) := by
    have h2 := N2_ge (S := S) (n := n)
    have hWK := W_le_Km (S := S) (n := n)
    have hK := (Km_ge (S := S) (n := n)).1
    have hWN : 10 ^ 14 * W S ≤ Nb S n ^ 2 := by
      have : W S ≤ Km S n ^ 4 := le_trans hWK (Nat.le_self_pow (by norm_num) _)
      calc 10 ^ 14 * W S ≤ 10 ^ 14 * Km S n ^ 4 := Nat.mul_le_mul_left _ this
        _ ≤ _ := h2
    have hWN' : (10 : ℝ) ^ 14 * W S ≤ (Nb S n : ℝ) ^ 2 := by exact_mod_cast hWN
    have hE := Eo_ge (S := S) (n := n)
    have hW1 : (1 : ℝ) ≤ W S := by exact_mod_cast (show 1 ≤ W S by unfold W; omega)
    unfold alpha
    push_cast
    generalize (Eo S n : ℝ) = E at *
    generalize (W S : ℝ) = w at *
    generalize (Nb S n : ℝ) = N at *
    clear * - hE hWN' hW1
    have hE0 : 0 < E := by linarith
    have hw0 : 0 < w := by linarith
    rw [mul_one_div, div_lt_iff₀ hE0]
    rw [show 1 / (10 ^ 9 * w) / 2 * E = E / (2 * 10 ^ 9 * w) by field_simp,
      lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨lt_of_lt_of_le key hl, lt_of_lt_of_le key hr⟩

/-! ## The area reduction on the instance -/

/-- A placement of the output pieces at the scale `τo` meeting the budget `outA + I0`. -/
def Fits (hW : WF S n) (t : Pc (tmpl S n) → P) : Prop :=
  (∀ k k', k ≠ k' → Disjoint (interior (Shift (outV hW (τo_Sm (n := n)) τo_pos k).set (t k)))
      (interior (Shift (outV hW (τo_Sm (n := n)) τo_pos k').set (t k')))) ∧
    volume (convexHull ℝ (⋃ k, Shift (outV hW (τo_Sm (n := n)) τo_pos k).set (t k))) ≤
      ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S (τo S n))

theorem fits_sound (hW : WF S n) {t : Pc (tmpl S n) → P} (h : Fits hW t) :
    ∃ u : ℕ → ℝ, S.Holds ((τo S n : ℝ) ^ 2) u :=
  area_sound hW (Eo S n) Eo_pos Eo_δ (fun _ _ h1 h2 _ h4 => Eo_p h1 h2 h4)
    (fun _ hi => Eo_a hW hi) Eo_1 τo_Sm τo_pos τo_hh τo_ρr τo_ρq (τo_ρC hW) t h.1 h.2

theorem fits_complete (hW : WF S n) {u : ℕ → ℝ} (hu : ∀ p, |u p| ≤ 8 * (τo S n : ℝ) ^ 2)
    (hH : S.Holds ((τo S n : ℝ) ^ 2) u) : ∃ t, Fits hW t :=
  area_complete hW τo_Sm hu hH τo_hh τo_pos (fun _ _ h1 h2 _ h4 => τo_par h1 h2 h4)

theorem τo_sq : 0 < (τo S n : ℝ) ^ 2 ∧ (τo S n : ℝ) ^ 2 ≤ 1 / 16 := by
  have h0 : (0 : ℝ) < τo S n := by exact_mod_cast τo_pos
  have hh := τo_hh (S := S) (n := n)
  have hW1 : (1 : ℝ) ≤ (W S : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ W S by unfold W; omega))
  have h1 : (τo S n : ℝ) ≤ 1 / 100 := by nlinarith
  exact ⟨by positivity, by nlinarith⟩

/-- **The area reduction, geometric form.** A nonempty `ETR-INV` instance has a solution iff the
output pieces of its signal system can be placed with disjoint interiors in a convex hull of area
at most `outA + I0`. -/
theorem etrInv_iff {cs : List InvConstraint} (hcs : cs ≠ []) :
    etrInv.accepts cs ↔ ∃ t, Fits (sys_WF hcs) t := by
  obtain ⟨hε, hε1⟩ := τo_sq (S := sys cs) (n := B * cs.length)
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨hH, hu⟩ := Sig.complete hε hε1 hx hc
    exact fits_complete _ hu hH
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := fits_sound _ ht
    exact Sig.sound hε hu

end Hull.Cham.Lay
