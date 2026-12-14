import Per.Roof
import CoreExpHof

/-!
# Exactness of the perimeter reduction (the end of `sec:alsbound`)

The accounting of the perimeter (`eq:perbound`) and the budget (`eq:realbudget`) give, after
division by `8 ε`, an inequality between the read signals `U` of the expanded system `Σ'` with the
supplied bits `B`, the read cut inputs `u p`, `v p` of the outputs and the core threshold `G₀`:
for every choice of directions `c p = direction (φ p)` on the arcs of the cuts,

  `K R + ∑ ((c·a - 1) u + (c·b - 1) v) ≤ ρ G₀`,

where `R` bounds the residuals of the rows of `Σ'` at `U` and the halving errors
(`|u p - ρ U (xSig p)| ≤ R`). If `K` is large enough (`ExactPar`), the core is a yes-instance
(`exact`):

* if `Σ'` with the bits `B` is infeasible, lemma B gives `1 ≤ MB R`, and the choice `φ = α`
  makes the left side larger than `ρ G₀`;
* otherwise lemma B gives an exact solution `w` within `MB R` of `U`; with the direction of
  `X a + Y b` (`X, Y` the outputs of `w`, nonnegative by the normal form) the left side is at least
  `K R + ρ ∑ clip σ X Y - (error)`, so the clip sum of `w` is at most `G₀`.

`arc_dir`: for `X, Y ≥ 0` and an arc `[β, α]` of length at most `π/2`, some direction on the arc
realizes `‖X a + Y b‖` (`a = direction α`, `b = direction β`).
-/

namespace Hull.Per

open ConnLean Schoenflies Real Hull.Core Hull.Core.Expand

noncomputable section

/-! ## The direction of a positive combination lies on the arc -/

theorem dotp_dir_comb (φ α β X Y : ℝ) :
    dotp (direction φ) (X • direction α + Y • direction β) = X * cos (φ - α) + Y * cos (φ - β) := by
  rw [dotp_add, dotp_comm (direction φ) (X • _), dotp_comm (direction φ) (Y • _),
    dotp_smul_left, dotp_smul_left, dotp_dir_dir, dotp_dir_dir, cos_sub_comm α, cos_sub_comm β]
  where cos_sub_comm (a b : ℝ) : cos (a - b) = cos (b - a) := by rw [← cos_neg, neg_sub]

theorem norm_comb_sq (α β X Y : ℝ) :
    ‖X • direction α + Y • direction β‖ ^ 2 = X ^ 2 + Y ^ 2 + 2 * X * Y * cos (α - β) := by
  rw [← dotp_self]
  simp only [dotp, direction, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp [cos_sub]
  nlinarith [sin_sq_add_cos_sq α, sin_sq_add_cos_sq β]

/-- **The maximizing direction is on the arc.** -/
theorem arc_dir {α β X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hβα : β ≤ α) (hπ : α - β ≤ π / 2) :
    ∃ φ ∈ Set.Icc β α, dotp (direction φ) (X • direction α + Y • direction β) =
      ‖X • direction α + Y • direction β‖ := by
  set h : ℝ → ℝ := fun φ => X * sin (α - φ) - Y * sin (φ - β) with hh
  have hc : ContinuousOn h (Set.Icc β α) := by
    apply Continuous.continuousOn; fun_prop
  have hs : 0 ≤ sin (α - β) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h0 : (0 : ℝ) ∈ Set.Icc (h α) (h β) := by
    simp only [hh, sub_self, sin_zero, mul_zero, zero_sub, sub_zero, Set.mem_Icc]
    constructor
    · nlinarith
    · nlinarith
  obtain ⟨φ, hφ, hφ0⟩ := intermediate_value_Icc' hβα hc h0
  refine ⟨φ, hφ, ?_⟩
  rw [dotp_dir_comb]
  obtain ⟨h1, h2⟩ := hφ
  have c1 : 0 ≤ cos (φ - α) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [pi_pos]⟩
  have c2 : 0 ≤ cos (φ - β) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hpos : 0 ≤ X * cos (φ - α) + Y * cos (φ - β) := by positivity
  have hsq : (X * cos (φ - α) + Y * cos (φ - β)) ^ 2 = ‖X • direction α + Y • direction β‖ ^ 2 := by
    rw [norm_comb_sq]
    have e0 : X * sin (α - φ) - Y * sin (φ - β) = 0 := hφ0
    have e1 : cos (α - β) = cos (φ - α) * cos (φ - β) - sin (α - φ) * sin (φ - β) := by
      rw [show α - β = (α - φ) + (φ - β) by ring, cos_add,
        show φ - α = -(α - φ) by ring, cos_neg]
    have p1 := sin_sq_add_cos_sq (φ - α)
    have p2 := sin_sq_add_cos_sq (φ - β)
    have s1 : sin (φ - α) = -sin (α - φ) := by rw [← sin_neg, neg_sub]
    rw [s1] at p1
    rw [e1]
    have : X * sin (α - φ) = Y * sin (φ - β) := by linarith
    have key : X ^ 2 + Y ^ 2 + 2 * X * Y * (cos (φ - α) * cos (φ - β) - sin (α - φ) * sin (φ - β)) -
        (X * cos (φ - α) + Y * cos (φ - β)) ^ 2 = (X * sin (α - φ) - Y * sin (φ - β)) ^ 2 := by
      have q1 : sin (α - φ) ^ 2 + cos (φ - α) ^ 2 = 1 := by nlinarith [p1]
      have q2 : sin (φ - β) ^ 2 + cos (φ - β) ^ 2 = 1 := p2
      linear_combination (-X ^ 2) * q1 + (-Y ^ 2) * q2
    have hz : (X * sin (α - φ) - Y * sin (φ - β)) ^ 2 = 0 := by rw [e0]; ring
    linarith
  have := abs_of_nonneg hpos
  rw [← this, ← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ## The halving chains -/

/-- A halving chain with residuals at most `R` ends within `R` of `2^-k` times its start. -/
theorem halv_err {h : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R) (k : ℕ)
    (hh : ∀ i < k, |2 * h (i + 1) - h i| ≤ R) : |h k - (1 / 2) ^ k * h 0| ≤ R := by
  induction k with
  | zero => simpa using hR
  | succ k ih =>
    have h1 := ih fun i hi => hh i (by omega)
    have h2 := hh k (by omega)
    have e : h (k + 1) - (1 / 2) ^ (k + 1) * h 0 =
        (2 * h (k + 1) - h k) / 2 + (h k - (1 / 2) ^ k * h 0) / 2 := by ring
    rw [e]
    calc _ ≤ |(2 * h (k + 1) - h k) / 2| + |(h k - (1 / 2) ^ k * h 0) / 2| := abs_add_le _ _
      _ = |2 * h (k + 1) - h k| / 2 + |h k - (1 / 2) ^ k * h 0| / 2 := by
          rw [abs_div, abs_div, abs_two]
      _ ≤ R := by linarith

/-! ## Exactness -/

variable {C : Instance}

theorem out_nonneg (hC : WF C) {B : ℕ → Bool} {w : ℕ → ℝ} (hw : Sol C B w) {p : ℕ}
    (hp : p < nO C) : 0 ≤ w (xSig C p) ∧ 0 ≤ w (ySig C p) := by
  have hmem : C.2.1[p]'hp ∈ C.2.1 := List.getElem_mem _
  obtain ⟨-, -, hx, hy⟩ := hC.2.1 _ hmem
  have tx := hw.tests _ hx
  have ty := hw.tests _ hy
  simp only [evalT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val] at tx ty
  rw [hw.xSig_eq hp, hw.ySig_eq hp]
  push_cast at tx ty
  constructor <;> linarith

theorem box_le {B : ℕ → Bool} {U : ℕ → ℝ} {R : ℝ} (hrows : ∀ r ∈ rows C B, r.eval U ≤ R)
    {a : ℕ} (ha : a < nS C) : |U a| ≤ 1 + R := by
  have h1 := hrows _ (mem_rows_box ha (List.mem_cons_self ..))
  have h2 := hrows _ (mem_rows_box ha (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [Row.eval_mk, Role.den] at h1 h2
  simp at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem clipSum_outS (hσ : ∀ o ∈ C.2.1, o.2.2 = σ) (w : ℕ → ℝ) :
    clipSum (outS C) w = ∑ p ∈ Finset.range (nO C), clip σ (w (xSig C p)) (w (ySig C p)) := by
  unfold clipSum
  conv_lhs => rw [← List.ofFn_getElem (xs := outS C), List.map_ofFn, List.sum_ofFn]
  rw [← outS_length (C := C), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < nO C := (outS_length (C := C)) ▸ i.2
  have h1 := outS_get (C := C) i
  rw [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hi] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  simp only [Function.comp_apply, h1, hσ _ (List.getElem_mem hi)]

/-- The conditions on the constants of the exactness argument. -/
structure ExactPar (C : Instance) (ρ θ₀ K : ℝ) : Prop where
  ρ0 : 0 < ρ
  θ0 : 0 ≤ θ₀
  θ1 : θ₀ ≤ 1
  K1 : ρ * |(C.2.2 : ℝ)| * MB C + nO C * (θ₀ ^ 2 / 2) * (ρ * MB C + ρ + 1) < K
  K2 : nO C * θ₀ ^ 2 * (1 + ρ * MB C) ≤ K

theorem one_sub_cos_le {φ α θ₀ : ℝ} (h : |φ - α| ≤ θ₀) :
    0 ≤ 1 - cos (φ - α) ∧ 1 - cos (φ - α) ≤ θ₀ ^ 2 / 2 := by
  obtain ⟨h0, h1⟩ := one_sub_dotp_dir φ α
  rw [dotp_dir_dir] at h0 h1
  refine ⟨h0, h1.trans ?_⟩
  have : (φ - α) ^ 2 ≤ θ₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

/-- A linear form with coefficients in `[-θ₀²/2, 0]` moves by at most `θ₀²/2` times the
displacement. -/
theorem lin_err {cu cv θ₀ u v u' v' : ℝ} (hu : 0 ≤ 1 - cu ∧ 1 - cu ≤ θ₀ ^ 2 / 2)
    (hv : 0 ≤ 1 - cv ∧ 1 - cv ≤ θ₀ ^ 2 / 2) :
    (cu - 1) * u' + (cv - 1) * v' - θ₀ ^ 2 / 2 * (|u - u'| + |v - v'|) ≤
      (cu - 1) * u + (cv - 1) * v := by
  have e1 : (1 - cu) * (u - u') ≤ θ₀ ^ 2 / 2 * |u - u'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hu.1).trans
      (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _))
  have e2 : (1 - cv) * (v - v') ≤ θ₀ ^ 2 / 2 * |v - v'| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hv.1).trans
      (mul_le_mul_of_nonneg_right hv.2 (abs_nonneg _))
  linarith

/-- **Exactness.** The inequality of the accounting and the budget, for every choice of
directions on the arcs of the cuts, gives a solution of the core. -/
theorem exact (hC : WF C) {σ : ℚ} (hσ : ∀ o ∈ C.2.1, o.2.2 = σ) {B : ℕ → Bool} {U : ℕ → ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hrows : ∀ r ∈ rows C B, r.eval U ≤ R) {ρ θ₀ K : ℝ}
    (hP : ExactPar C ρ θ₀ K) {u v : ℕ → ℝ}
    (hu : ∀ p < nO C, |u p - ρ * U (xSig C p)| ≤ R) (hv : ∀ p < nO C, |v p - ρ * U (ySig C p)| ≤ R)
    {α β : ℕ → ℝ} (hab : ∀ p < nO C, cos (α p - β p) = ec σ)
    (hαβ : ∀ p < nO C, β p ≤ α p ∧ α p - β p ≤ θ₀)
    (hper : ∀ φ : ℕ → ℝ, (∀ p < nO C, φ p ∈ Set.Icc (β p) (α p)) →
      K * R + ∑ p ∈ Finset.range (nO C),
        ((cos (φ p - α p) - 1) * u p + (cos (φ p - β p) - 1) * v p) ≤ ρ * C.2.2) :
    yes C := by
  have hρ := hP.ρ0
  have hθ := hP.θ0
  have hMB : (0 : ℝ) ≤ MB C := Nat.cast_nonneg _
  have hcoef : ∀ p < nO C, ∀ φ ∈ Set.Icc (β p) (α p),
      (0 ≤ 1 - cos (φ - α p) ∧ 1 - cos (φ - α p) ≤ θ₀ ^ 2 / 2) ∧
      (0 ≤ 1 - cos (φ - β p) ∧ 1 - cos (φ - β p) ≤ θ₀ ^ 2 / 2) := by
    intro p hp φ hφ
    obtain ⟨h1, h2⟩ := hαβ p hp
    obtain ⟨f1, f2⟩ := hφ
    refine ⟨one_sub_cos_le ?_, one_sub_cos_le ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  by_cases feas : ∃ w, Sol C B w
  · obtain ⟨w, hw, hwbox, hwd⟩ := lemmaB C B hR hrows feas
    have hπ : θ₀ ≤ π / 2 := hP.θ1.trans (by linarith [pi_gt_three])
    have hφ : ∀ p, ∃ φ, p < nO C → φ ∈ Set.Icc (β p) (α p) ∧
        dotp (direction φ) (w (xSig C p) • direction (α p) + w (ySig C p) • direction (β p)) =
          ‖w (xSig C p) • direction (α p) + w (ySig C p) • direction (β p)‖ := by
      intro p
      by_cases hp : p < nO C
      · obtain ⟨hx, hy⟩ := out_nonneg hC hw hp
        obtain ⟨h1, h2⟩ := hαβ p hp
        obtain ⟨φ, h3, h4⟩ := arc_dir hx hy h1 (h2.trans hπ)
        exact ⟨φ, fun _ => ⟨h3, h4⟩⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose φ hφ using hφ
    have hlb := hper φ fun p hp => (hφ p hp).1
    have hterm : ∀ p ∈ Finset.range (nO C),
        ρ * clip σ (w (xSig C p)) (w (ySig C p)) - θ₀ ^ 2 * (1 + ρ * MB C) * R ≤
          (cos (φ p - α p) - 1) * u p + (cos (φ p - β p) - 1) * v p := by
      intro p hp
      rw [Finset.mem_range] at hp
      obtain ⟨h1, h2⟩ := hφ p hp
      set X := w (xSig C p)
      set Y := w (ySig C p)
      have hclip : (cos (φ p - α p) - 1) * X + (cos (φ p - β p) - 1) * Y = clip σ X Y := by
        rw [dotp_dir_comb] at h2
        have hn := norm_smul_add_clip (norm_direction (α p)) (norm_direction (β p))
          (by rw [dotp_dir_dir]; exact hab p hp) X Y
        rw [hn] at h2
        linarith
      obtain ⟨cα, cβ⟩ := hcoef p hp _ h1
      have e := lin_err (u := u p) (v := v p) (u' := ρ * X) (v' := ρ * Y) cα cβ
      have hx : |u p - ρ * X| ≤ R + ρ * (MB C * R) := by
        have a1 := hu p hp
        have a2 : |U (xSig C p) - X| ≤ MB C * R := hwd _ (by rw [nS_eq]; unfold xSig; omega)
        calc |u p - ρ * X| = |(u p - ρ * U (xSig C p)) + ρ * (U (xSig C p) - X)| := by ring_nf
          _ ≤ |u p - ρ * U (xSig C p)| + |ρ * (U (xSig C p) - X)| := abs_add_le _ _
          _ ≤ R + ρ * (MB C * R) := by
            rw [abs_mul, abs_of_pos hρ]
            exact add_le_add a1 (mul_le_mul_of_nonneg_left a2 hρ.le)
      have hy : |v p - ρ * Y| ≤ R + ρ * (MB C * R) := by
        have a1 := hv p hp
        have a2 : |U (ySig C p) - Y| ≤ MB C * R := hwd _ (by rw [nS_eq]; unfold ySig; omega)
        calc |v p - ρ * Y| = |(v p - ρ * U (ySig C p)) + ρ * (U (ySig C p) - Y)| := by ring_nf
          _ ≤ |v p - ρ * U (ySig C p)| + |ρ * (U (ySig C p) - Y)| := abs_add_le _ _
          _ ≤ R + ρ * (MB C * R) := by
            rw [abs_mul, abs_of_pos hρ]
            exact add_le_add a1 (mul_le_mul_of_nonneg_left a2 hρ.le)
      have e3 : (cos (φ p - α p) - 1) * (ρ * X) + (cos (φ p - β p) - 1) * (ρ * Y) =
          ρ * clip σ X Y := by rw [← hclip]; ring
      have e4 : θ₀ ^ 2 / 2 * (|u p - ρ * X| + |v p - ρ * Y|) ≤ θ₀ ^ 2 * (1 + ρ * MB C) * R := by
        have : θ₀ ^ 2 / 2 * (|u p - ρ * X| + |v p - ρ * Y|) ≤
            θ₀ ^ 2 / 2 * ((R + ρ * (MB C * R)) + (R + ρ * (MB C * R))) :=
          mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)
        linarith
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    rw [← clipSum_outS hσ w] at hsum
    have hK : (nO C : ℝ) * (θ₀ ^ 2 * (1 + ρ * MB C) * R) ≤ K * R := by
      have := mul_le_mul_of_nonneg_right hP.K2 hR
      linarith
    have : ρ * clipSum (outS C) w ≤ ρ * C.2.2 := by linarith
    have hc : clipSum (outS C) w ≤ C.2.2 := le_of_mul_le_mul_left this hρ
    exact (yes_iff C).2 ⟨B, w, hwbox, hw, hc⟩
  · exfalso
    have h1 := lemmaB_infeasible C B feas hrows
    have hR0 : 0 < R := by
      by_contra h
      have : R = 0 := le_antisymm (not_lt.1 h) hR
      rw [this, mul_zero] at h1
      linarith
    have hlb := hper α fun p hp => ⟨(hαβ p hp).1, le_rfl⟩
    have hterm : ∀ p ∈ Finset.range (nO C),
        -(θ₀ ^ 2 / 2 * (ρ + ρ * R + R)) ≤
          (cos (α p - α p) - 1) * u p + (cos (α p - β p) - 1) * v p := by
      intro p hp
      rw [Finset.mem_range] at hp
      rw [sub_self, cos_zero, sub_self, zero_mul, zero_add]
      obtain ⟨-, cβ⟩ := hcoef p hp _ ⟨(hαβ p hp).1, le_rfl⟩
      have hb := box_le hrows (a := ySig C p) (by rw [nS_eq]; unfold ySig; omega)
      have hvp : |v p| ≤ ρ + ρ * R + R := by
        have a1 := hv p hp
        calc |v p| = |(v p - ρ * U (ySig C p)) + ρ * U (ySig C p)| := by ring_nf
          _ ≤ |v p - ρ * U (ySig C p)| + |ρ * U (ySig C p)| := abs_add_le _ _
          _ ≤ R + ρ * (1 + R) := by
            rw [abs_mul, abs_of_pos hρ]
            exact add_le_add a1 (mul_le_mul_of_nonneg_left hb hρ.le)
          _ = ρ + ρ * R + R := by ring
      have : (1 - cos (α p - β p)) * v p ≤ θ₀ ^ 2 / 2 * (ρ + ρ * R + R) :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hvp) cβ.1).trans
          (mul_le_mul_of_nonneg_right cβ.2 (by positivity))
      have e : (cos (α p - β p) - 1) * v p = -((1 - cos (α p - β p)) * v p) := by ring
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hG : ρ * (C.2.2 : ℝ) ≤ ρ * |(C.2.2 : ℝ)| * MB C * R := by
      have a := le_abs_self (C.2.2 : ℝ)
      have b : ρ * |(C.2.2 : ℝ)| ≤ ρ * |(C.2.2 : ℝ)| * (MB C * R) :=
        le_mul_of_one_le_right (by positivity) h1
      nlinarith
    have hρR : ρ ≤ ρ * MB C * R := by nlinarith
    have hK := mul_lt_mul_of_pos_right hP.K1 hR0
    have hA : (nO C : ℝ) * (θ₀ ^ 2 / 2) * ρ ≤ (nO C : ℝ) * (θ₀ ^ 2 / 2) * (ρ * MB C * R) :=
      mul_le_mul_of_nonneg_left hρR (by positivity)
    linarith

end

end Hull.Per
