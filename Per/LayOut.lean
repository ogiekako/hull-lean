import Per.LayPath
import Per.LayRoof

/-!
# The output conditions of the layout of a core instance

For the layout of `Sys.sys C k σ αη` the output modifications satisfy `PLay.OutOK` with least run
`wm = ρl` and floor bound `fm = 1024 ε (F + 2)`: the floors of the tests are `γ c₀` (with
`|c₀| ≤ 2`, `γ ≤ 1024`), `-γ F` or `0`, those of the cuts `-F` or `0`; the tips are the posts and
the corners of the test and unused blocks, which avoid the four columns of every cut.
-/

namespace Hull.Per

open Hull.Core Hull.Core.Expand

namespace Sys

variable {C : Instance} {k : ℕ} {σ αη : ℚ} {P : LPar}

/-! ## The constants of the tests -/

theorem fixedRows_cst (hC : WF C) {r : Row} (hr : r ∈ fixedRows C) : |r.cst| ≤ 2 := by
  simp only [fixedRows, List.mem_append, chainRows, boxRows, List.mem_flatMap,
    List.mem_range] at hr
  rcases hr with (hr | ⟨x, -, hr⟩) | ⟨x, -, hr⟩
  · obtain ⟨T, hT, t', o', rfl⟩ := mem_useAux_role hr
    have := (hC.1 T hT).2.2.2
    simp only [Row.cst, Role.den]
    push_cast
    rw [abs_div]
    have h4 : |(T.2 : ℚ)| ≤ 4 := by exact_mod_cast this
    rw [abs_two]; linarith
  · unfold chainPair at hr
    split at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [Row.cst]
    · simp at hr
  · simp only [boxPair, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [Row.cst, Role.den]

theorem ordRaw_cst (hC : WF C) {R : Raw} (hR : R ∈ ordRaw C k) : |R.2| ≤ 2 := by
  simp only [ordRaw, List.mem_append, List.mem_map] at hR
  rcases hR with ⟨r, hr, rfl⟩ | hR
  · exact fixedRows_cst hC hr
  · simp only [halvAll, List.mem_flatMap, List.mem_range, halvRaw, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hR
    obtain ⟨p, -, i, -, h⟩ := hR
    rcases h with (rfl | rfl) | (rfl | rfl) <;> simp

/-- Every test has scale at most `1024` and constant at most `2`. -/
theorem tests_γc (hC : WF C) {i : ℕ} {T : GTest} (h : (tests C k)[i]? = some T) :
    0 ≤ T.γ ∧ T.γ ≤ 1024 ∧ |T.c0| ≤ 2 := by
  rcases tests_get C k h with ⟨-, rfl⟩ | ⟨-, hi, R, hR, rfl⟩ | ⟨-, -, rfl⟩
  · unfold bitT; split_ifs <;> norm_num
  · have hc := ordRaw_cst (k := k) hC (List.mem_of_getElem? hR)
    refine ⟨by unfold ordTest γo; dsimp only; positivity, ?_, hc⟩
    unfold ordTest γo
    dsimp only
    have : (((i - 2 * nB C + 1 : ℕ) : ℚ)) ≤ (nC C k : ℚ) + 1 := by
      have : i - 2 * nB C + 1 ≤ nC C k + 1 := by unfold nC; omega
      exact_mod_cast this
    have hpos : (0 : ℚ) < 2 * ((nC C k : ℚ) + 1) := by positivity
    have : (((i - 2 * nB C + 1 : ℕ) : ℚ)) / (2 * ((nC C k : ℚ) + 1)) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    nlinarith
  · unfold joinT; split_ifs <;> norm_num

theorem abs_flo_le (hC : WF C) {F : ℚ} (hF : 0 ≤ F) (s : ℕ) :
    |(sys C k σ αη).flo F s| ≤ 1024 * (F + 2) := by
  unfold GSys.flo
  split_ifs with h0 h1
  · simp; positivity
  · unfold GSys.cutFloor; split_ifs
    · rw [abs_neg, abs_of_nonneg hF]; linarith
    · simp; positivity
  · split
    · rename_i T hT
      obtain ⟨g0, g1, hc⟩ := tests_γc (k := k) hC hT
      unfold GSys.testFloor
      have hγc : |T.γ * T.c0| ≤ 2048 := by
        rw [abs_mul, abs_of_nonneg g0]; nlinarith [abs_nonneg T.c0]
      split_ifs
      · rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by positivity) (le_trans (le_abs_self _) (by linarith))
      · simp; positivity
      · linarith
      · rw [abs_neg, abs_mul, abs_of_nonneg g0, abs_of_nonneg hF]; nlinarith
      · simp; positivity
    · simp; positivity

/-! ## The roof conditions -/

theorem γB_ge (j : ℕ) : 1 ≤ (sys C k σ αη).γB j := by
  unfold GSys.γB
  split_ifs
  · exact le_rfl
  · split
    · rename_i T hT
      rcases tests_get C k hT with ⟨-, rfl⟩ | ⟨-, -, R, -, rfl⟩ | ⟨-, -, rfl⟩
      · unfold bitT; split_ifs <;> norm_num
      · unfold ordTest γo; dsimp only
        have : (0 : ℚ) ≤ ((j - (sys C k σ αη).cuts.length - 2 * nB C + 1 : ℕ) : ℚ) /
            (2 * ((nC C k : ℚ) + 1)) := by positivity
        nlinarith
      · unfold joinT; split_ifs <;> norm_num
    · exact le_rfl

/-- The roof conditions of the layout of a core instance. -/
theorem SysPar.roofPar (h : SysPar C k σ αη P) (hp : 0 < P.p) (hpN : (P.N : ℚ) * P.p ≤ 1 / 1000)
    (hD : 0 ≤ P.D) (hmD : ((P.m : ℚ) + 1) * P.D ≤ P.p / 1000)
    (hσD : ((nO C : ℚ) + 1) * σ ≤ P.D) : RoofPar (sys C k σ αη) P where
  p0 := hp
  pN := hpN
  D0 := hD
  mD := hmD
  σ0 := h.σ0
  σD := by rw [show (sys C k σ αη).cuts.length = nO C from length_cuts C k]; exact hσD
  γ1 := γB_ge
  cuts := by
    rw [show (sys C k σ αη).cuts.length = nO C from length_cuts C k]
    have := h.blocks; omega
  seam := seam_of_ok h.ok

/-! ## The output conditions -/

/-- The parameters of the output on top of `SysPar`. -/
structure OutPar (P : LPar) : Prop where
  p0 : 0 ≤ P.p
  pA : P.p ≤ P.ρl * P.δa / 100
  F0 : 0 ≤ P.F
  ε0 : 0 ≤ P.ε
  pl : 4 * (P.ε * (1024 * (P.F + 2))) ≤ P.pl

theorem SysPar.δa_le_one (h : SysPar C k σ αη P) : P.δa ≤ 1 := by
  have h1 := h.δa1
  have h0 := h.δa0
  have : (0 : ℚ) ≤ nSig C k := Nat.cast_nonneg _
  nlinarith

/-- **The output conditions of the layout of a core instance.** -/
theorem SysPar.outOK (h : SysPar C k σ αη P) (ho : OutPar P) (hr : RoofPar (sys C k σ αη) P) :
    ((sys C k σ αη).play P).OutOK P.ρl (P.ε * (1024 * (P.F + 2))) := by
  have hδa := h.δa_le_one
  have hda0 := h.δa0
  have hρ0 := h.ρ0
  have hcl : (sys C k σ αη).cuts.length = nO C := length_cuts C k
  have hlen := length_tests C k
  have hblk := h.blocks
  have hN : P.N = 12 * P.m + 6 := rfl
  refine
    { p0 := ho.p0
      pw := ?_
      pA := fun i => ?_
      flo := fun s => ?_
      sh := fun b e => ?_
      fm := ho.pl
      scN := fun b e => ?_
      scI := fun b e b' e' he => ?_
      tipX := hr.tipX
      tipC := fun s t c hst => ?_
      pairedN := fun r hr' => ?_
      ancP := fun i => ?_ }
  · have := ho.pA
    have : P.ρl * P.δa ≤ P.ρl := mul_le_of_le_one_right hρ0.le hδa
    show P.p ≤ P.ρl / 100
    linarith
  · show P.p ≤ P.ρl * (P.δa * (1 + ((i : ℕ) : ℚ))) / 100 ∧
      P.p ≤ P.ρl * (P.δa * (1 + (nSig C k : ℚ) + ((i : ℕ) : ℚ))) / 100
    have hi : (0 : ℚ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hn : (0 : ℚ) ≤ nSig C k := Nat.cast_nonneg _
    have := ho.pA
    constructor <;> nlinarith [mul_pos hρ0 hda0]
  · show |P.ε * (sys C k σ αη).flo P.F s| ≤ P.ε * (1024 * (P.F + 2))
    rw [abs_mul, abs_of_nonneg ho.ε0]
    exact mul_le_mul_of_nonneg_left (abs_flo_le h.hC ho.F0 s) ho.ε0
  · show 0 ≤ (if e = 1 then P.ε * 16 else 0) ∧
      (if e = 1 then P.ε * 16 else 0) ≤ P.ε * (1024 * (P.F + 2))
    have := ho.F0
    have := ho.ε0
    split_ifs <;> constructor <;> nlinarith
  · show 12 * ((sys C k σ αη).cuts.length + 2 * (b : ℕ) + e) + 6 - 1 + 1 < P.N
    have := b.2; have := e.2
    change (b : ℕ) < nB C at *
    omega
  · change 12 * ((sys C k σ αη).cuts.length + 2 * (b : ℕ) + e) + 6 - 1 =
      12 * ((sys C k σ αη).cuts.length + 2 * (b' : ℕ) + e') + 6 - 1 at he
    have := e.2; have := e'.2
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have hc : (c : ℕ) < nO C := by have := c.2; change (c : ℕ) < (sys C k σ αη).cuts.length at this; omega
    change GSys.tip (sys C k σ αη) P s = some t at hst
    unfold GSys.tip at hst
    show s + 2 ≠ 12 * (c : ℕ) + 6 + 1 ∧ s + 1 ≠ 12 * (c : ℕ) + 6 + 1 ∧ s ≠ 12 * (c : ℕ) + 6 + 1 ∧
      s ≠ 12 * (c : ℕ) + 6 + 1 + 1
    split_ifs at hst with h1 h2 h3
    · omega
    · omega
    · rw [hcl] at h3; omega
  · change decide (2 ≤ r ∧ r < 3 * nSig C k + 2 ∧ r % 3 ≠ 1) = true at hr'
    simp only [decide_eq_true_eq] at hr'
    have := h.rows
    show r + 1 < P.N
    omega
  · have hi : (i : ℕ) < nSig C k := i.2
    show decide (2 ≤ 3 * (i : ℕ) + 3 - 1 ∧ 3 * (i : ℕ) + 3 - 1 < 3 * nSig C k + 2 ∧
        (3 * (i : ℕ) + 3 - 1) % 3 ≠ 1) = true ∧
      decide (2 ≤ 3 * (i : ℕ) + 3 ∧ 3 * (i : ℕ) + 3 < 3 * nSig C k + 2 ∧
        (3 * (i : ℕ) + 3) % 3 ≠ 1) = true
    simp only [decide_eq_true_eq]
    omega

end Sys

end Hull.Per
