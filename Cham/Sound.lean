import Cham.ChainHull
import Cham.LockApp

/-!
# Soundness of the area reduction

A solution of the output instance (translations of the output pieces with disjoint interiors whose
convex hull has area at most `L = outA + I0`) gives a solution of the signal system: translate the
base to `0`, lock the pieces (`lock_out`, with `ρ = τ (Cδ + W³)`, which bounds `I0` and the
distance of the output from the zero tiling), and read the signals (`Plc.sound`).
-/

namespace Hull.Cham.Lay

open Sig MeasureTheory Set
open scoped Pointwise

variable {S : Sys} {n : ℕ}

/-! ## The nominal outline against the zero tiling -/

/-- **The nominal outline is at most the area of the zero tiling.** -/
theorem outA_le_Aof (hW : WF S n) : outA (W S) (H n) (Tb S n) ≤ Aof (Kz hW) := by
  have hU := (tmpl_OK hW).union_zero
  have hT : (0 : ℝ) < Tb S n := by exact_mod_cast Tb_pos
  have hW4 : (4 : ℝ) ≤ W S := by have := W_ge hW; exact_mod_cast (show 4 ≤ W S by omega)
  have hH1 : (1 : ℝ) ≤ H n := by exact_mod_cast (show 1 ≤ H n by unfold H; omega)
  set B := HSet (B0Rep ((tmpl S n).W) ((tmpl S n).H) ((tmpl S n).T)) with hB
  have mem : ∀ a b : ℝ, -7 ≤ a → a ≤ (W S : ℝ) + 7 → b ≤ H n → -a + 7 * b ≤ 7 * H n →
      a + 7 * b ≤ 7 * H n + W S → -a - 5 * b ≤ 5 * Tb S n + 7 → a - 5 * b ≤ 5 * Tb S n + W S + 7 →
      InS B (a, b) := by
    intro a b h1 h2 h3 h4 h5 h6 h7
    unfold InS
    rw [hB, mem_B0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have p1 : InS B (-7, 0) := mem _ _ le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have p2 : InS B (-7, -(Tb S n : ℝ)) := mem _ _ le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have p3 : InS B (apx (W S) (Tb S n)) := by
    unfold apx
    exact mem _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have p4 : InS B ((W S : ℝ) + 7, -(Tb S n : ℝ)) := mem _ _ (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have p5 : InS B ((W S : ℝ) + 7, 0) := mem _ _ (by linarith) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have w1 : InS B (-7 + 0, 0) := mem _ _ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have w2 : InS B (-7 + 0, (H n : ℝ) - 1 + 0) := mem _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have w3 : InS B (0, (H n : ℝ) + 0) := mem _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have v1 : InS B ((W S : ℝ) + 7 + 0, 0) := mem _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have v2 : InS B ((W S : ℝ) + 7 + 0, (H n : ℝ) - 1 + 0) := mem _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have v3 : InS B ((W S : ℝ) + 0, (H n : ℝ) + 0) := mem _ _ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have key := outline (convex_hSet _) p1 p2 p3 p4 p5 w1 w2 w3 v1 v2 v3
    [] (incr_cons2 (by dsimp only; linarith) (List.isChain_singleton _)) (by simp)
    (by simp) (by simp) le_rfl le_rfl hW4 hH1
  have e : outA (W S) (H n) (Tb S n) + (trap ((0, (H n : ℝ) + 0) :: [] ++ [((W S : ℝ) + 0,
      (H n : ℝ) + 0)]) - (H n : ℝ) * ((W S : ℝ) + 0 - 0)) + ((H n : ℝ) + 1) * (0 - 0) / 2 +
      (Tb S n : ℝ) / 2 * (max (-0) 0 + max 0 0) = outA (W S) (H n) (Tb S n) := by
    simp only [List.nil_append, List.cons_append, trap2]; simp; ring
  rw [e] at key
  -- the union of the zero tiling is `B₀`
  have hUB : B = ⋃ k, (tmplV hW k).set := by
    rw [← hU]; unfold Union
    exact iUnion_congr fun k => hSet_L0 hW k
  have hvol : volume B ≤ ∑ k, volume (tmplV hW k).set := by
    rw [hUB]; exact measure_iUnion_fintype_le _ _
  have hfin : ∀ k, volume (tmplV hW k).set ≠ ⊤ := fun k => (tmplV hW k).isCompact.measure_ne_top
  have hsum : Aof (Kz hW) = ∑ k, (volume (tmplV hW k).set).toReal := by
    unfold Aof
    simp only [kset_Kz]
    exact (eP S n).sum_comp (fun k => (volume (tmplV hW k).set).toReal)
  rw [hsum, ← ENNReal.toReal_sum (fun k _ => hfin k)]
  rw [← ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 (fun k _ => hfin k))]
  exact key.trans hvol

/-! ## The nominal area is small -/

theorem trap_le (h : ℝ) : ∀ (p : ℝ × ℝ) (l : List (ℝ × ℝ)), Incr (p :: l) →
    (∀ z ∈ p :: l, z.2 ≤ h) → trap (p :: l) ≤ h * (lastX (p :: l) - p.1)
  | p, [], _, _ => by simp [trap, lastX]
  | p, q :: l, hi, hz => by
    rw [trap, show lastX (p :: q :: l) = lastX (q :: l) from rfl]
    have h1 := (List.isChain_cons_cons.1 hi).1
    have ih := trap_le h q l (List.isChain_cons_cons.1 hi).2
      (fun z hz' => hz z (List.mem_cons_of_mem _ hz'))
    have := hz p List.mem_cons_self
    have := hz q (List.mem_cons_of_mem _ List.mem_cons_self)
    have : (q.1 - p.1) * (p.2 + q.2) ≤ (q.1 - p.1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

variable {τ : ℚ}

theorem chn0_le (hτ : 0 ≤ τ) : ∀ m j, j + m = nB S → ∀ p ∈ chn0 S τ m j,
    p.2 ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by
  have hy : ∀ s, s < W S → (rp0 S τ s).2 ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by
    intro s hs; have := abs_le.1 (tipY_abs hτ hs); unfold rp0; dsimp only; linarith
  intro m
  induction m with
  | zero =>
    intro j hj p hp
    simp only [chn0, List.mem_singleton] at hp
    subst hp
    exact hy _ (by unfold W; omega)
  | succ m ih =>
    intro j hj p hp
    have hjB : j < nB S := by omega
    simp only [chn0, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact hy _ (by unfold W; omega)
    · obtain ⟨b, hb⟩ := blocks_some hjB
      unfold blk0 at hp
      rw [hb] at hp
      cases b with
      | fP r t σ =>
        obtain ⟨-, -, -, hjt, -⟩ := blocks_fP hb
        simp only [List.mem_singleton] at hp; subst hp
        have := abs_le.1 (tipT_abs hτ hjt)
        unfold tp0; dsimp only; linarith
      | lin _ =>
        simp only [List.mem_singleton] at hp; subst hp
        exact hy _ (by unfold W; omega)
      | fB _ _ _ =>
        simp only [List.mem_singleton] at hp; subst hp
        exact hy _ (by unfold W; omega)
    · exact ih (j + 1) (by omega) p hp

/-- **The nominal area above `H` is at most `τ W³`.** -/
theorem I0_le (hτ : 0 ≤ τ) : I0 S τ ≤ (τ : ℝ) * (W S : ℝ) ^ 3 := by
  obtain ⟨hi, -⟩ := chn0_ok (S := S) hτ (nB S) 0 (by omega) ((W S : ℝ), 0)
    (by dsimp only; rw [show W S = 12 * nB S + 1 from rfl]; push_cast; linarith) le_rfl
  have hle := chn0_le (S := S) hτ (nB S) 0 (by omega)
  have hτ' : (0 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hh : (0 : ℝ) ≤ (τ : ℝ) * (W S : ℝ) ^ 2 := by positivity
  obtain ⟨t, ht⟩ := chn0_head (S := S) (τ := τ) (nB S) 0
  unfold I0
  rw [ht] at hi hle ⊢
  have hinc : Incr ((0, 0) :: (rp0 S τ (12 * 0) :: t ++ [((W S : ℝ), 0)])) := by
    refine incr_cons2 ?_ hi
    unfold rp0; simp
  have := trap_le ((τ : ℝ) * (W S : ℝ) ^ 2) (0, 0) (rp0 S τ (12 * 0) :: t ++ [((W S : ℝ), 0)]) hinc
    (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hh
      rcases List.mem_append.1 hz with hz | hz
      · exact hle z hz
      · simp only [List.mem_singleton] at hz; subst hz; exact hh)
  have hlast : lastX ((0, 0) :: (rp0 S τ (12 * 0) :: t ++ [((W S : ℝ), 0)])) = W S := by
    rw [← List.cons_append, lastX_split _ [] _]; rfl
  rw [hlast] at this
  calc trap ((0, 0) :: rp0 S τ (12 * 0) :: t ++ [((W S : ℝ), 0)])
      = trap ((0, 0) :: (rp0 S τ (12 * 0) :: t ++ [((W S : ℝ), 0)])) := rfl
    _ ≤ (τ : ℝ) * (W S : ℝ) ^ 2 * ((W S : ℝ) - (0, (0 : ℝ)).1) := this
    _ = (τ : ℝ) * (W S : ℝ) ^ 3 := by simp; ring

/-! ## Translating a solution -/

theorem shift_sub (K : Set P) (t c : P) : Shift K (t - c) = (-c) +ᵥ Shift K t := by
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  simp only [Shift, mem_setOf_eq, neg_neg, vadd_eq_add]
  constructor <;> intro h <;> convert h using 1 <;> abel

/-- The slack of the lock: `ρ = τ (Cδ + W³)`. -/
def ρq (S : Sys) (τ : ℚ) : ℚ := τ * (Cδ S + (W S : ℚ) ^ 3)

/-- **Soundness of the area reduction.** Every solution of the output instance (budget
`outA + I0`) gives a solution of the signal system at `ε = τ²`, for `τ` small against the lock. -/
theorem area_sound (hW : WF S n) (E : ℕ) (hE0 : 0 < E)
    (hEδ : 6 * (1 / (E : ℝ)) < 1 / 2000)
    (hEp : ∀ r s, 1 ≤ r → r < H n → 1 ≤ s → s < W S → 120 * (1 / (E : ℝ)) < par S n (rkL S r s))
    (hEa : ∀ i, i < n → 2400 * (1 / (E : ℝ)) < aL S n i ∧ 2400 * (1 / (E : ℝ)) < aR S n i)
    (hE1 : 1 / (E : ℝ) ≤ 1 / 100)
    (hs : Sm S τ τ) (hτ : 0 < τ) (hh : (τ : ℝ) * (W S : ℝ) ^ 2 ≤ 1 / 100)
    (hρr : (ρq S τ : ℝ) ≤ (rq S : ℝ))
    (hρq : 4 * (ρq S τ : ℝ) < q₀ (NP S n) E (M₀ S n))
    (hρC : 4 * Dl (Kz hW) (rq S) (R₁ S n) ^ 2 * C0 (NP S n) (rq S) (R₁ S n) * (ρq S τ : ℝ) <
      q₀ (NP S n) E (M₀ S n) ^ 2 * (rq S : ℝ) ^ 2)
    (t : Pc (tmpl S n) → P)
    (hdisj : ∀ k k', k ≠ k' →
      Disjoint (interior (Shift (outV hW hs hτ k).set (t k)))
        (interior (Shift (outV hW hs hτ k').set (t k'))))
    (harea : volume (convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t k))) ≤
      ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ)) :
    ∃ u : ℕ → ℝ, S.Holds ((τ : ℝ) ^ 2) u := by
  set c := t .base
  set t' : Pc (tmpl S n) → P := fun k => t k - c with ht'
  have hshift : ∀ k, Shift (outV hW hs hτ k).set (t' k) = (-c) +ᵥ Shift (outV hW hs hτ k).set (t k) :=
    fun k => shift_sub _ _ _
  have hU : (⋃ k, Shift (outV hW hs hτ k).set (t' k)) =
      (-c) +ᵥ ⋃ k, Shift (outV hW hs hτ k).set (t k) := by
    simp_rw [hshift]; rw [Set.vadd_set_iUnion]
  have hhull : convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t' k)) =
      (-c) +ᵥ convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t k)) := by
    rw [hU, convexHull_vadd]
  have hvol : volume (convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t' k))) ≤
      ENNReal.ofReal (outA (W S) (H n) (Tb S n) + I0 S τ) := by
    rw [hhull, measure_vadd]; exact harea
  have hτ0 : (0 : ℝ) ≤ τ := by exact_mod_cast hτ.le
  have hρ0 : (0 : ℝ) < ρq S τ := by
    have : (0 : ℚ) < ρq S τ := by
      unfold ρq Cδ; have := W_pos (S := S); positivity
    exact_mod_cast this
  have hτρ : ((τ * Cδ S : ℚ) : ℝ) ≤ ρq S τ := by
    have : τ * Cδ S ≤ ρq S τ := by
      unfold ρq
      have : (0 : ℚ) ≤ τ * (W S : ℚ) ^ 3 := by have := hτ.le; positivity
      linarith [mul_add τ (Cδ S) ((W S : ℚ) ^ 3)]
    exact_mod_cast this
  have hI0 : I0 S τ ≤ (ρq S τ : ℝ) := by
    have := I0_le (S := S) hτ.le
    have hC : (0 : ℝ) ≤ (τ : ℝ) * Cδ S := by
      have : (0 : ℚ) ≤ τ * Cδ S := by unfold Cδ; have := hτ.le; positivity
      exact_mod_cast this
    unfold ρq; push_cast; linarith
  have harea' : volume (convexHull ℝ (⋃ k, Shift (outV hW hs hτ k).set (t' k))) ≤
      ENNReal.ofReal (Aof (Kz hW) + ρq S τ) :=
    hvol.trans (ENNReal.ofReal_le_ofReal (by linarith [outA_le_Aof hW]))
  have hdisj' : ∀ k k', k ≠ k' →
      Disjoint (interior (Shift (outV hW hs hτ k).set (t' k)))
        (interior (Shift (outV hW hs hτ k').set (t' k'))) := by
    intro k k' hk
    rw [hshift, hshift, interior_vadd, interior_vadd, Set.disjoint_vadd_set]
    exact hdisj k k' hk
  have hb : t' .base = 0 := sub_self _
  have hlock := lock_out hW hs hτ E hρ0 hρr hρq hρC hτρ t' hdisj' hb harea'
  have hE : (0 : ℝ) < E := by exact_mod_cast hE0
  let pl : Plc hW hs hτ (1 / (E : ℝ)) :=
    { t := t'
      disj := hdisj'
      small := fun k c => by
        have := hlock k c
        rw [le_div_iff₀ hE]; linarith [mul_comm (E : ℝ) |t' k c|]
      base := hb }
  exact ⟨_, pl.sound (by positivity) hEδ hEp hEa hE1 hh hvol⟩

end Hull.Cham.Lay