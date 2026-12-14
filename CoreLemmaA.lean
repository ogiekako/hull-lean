import CoreALSComplete

/-!
# Lemma A: `ALS → core`

`toCore I σs = nf (FromALS.gen I σs)` is a core in normal form, with the angles `σs` (the angle
`σ₀` of the balancing pair, then one angle per affine map of `I`), and with the same answer as the
`ALS` instance `I` (`research/perimeter-core/README.md` §5).

This file assembles the completeness of `FromALS.gen` (the extension of a solution of `I` by the
greedy rotations) and the three statements `toCore_WF`, `toCore_angles`, `toCore_correct`.
-/

open Real ConnLean

namespace Hull.Core

namespace FromALS

/-! ## Bounds on the data -/

theorem abs_sumTerms_le (l : List (ℕ × ℤ)) {v : ℕ → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    |ALS.sumTerms l v| ≤ (((l.map fun t => |t.2|).sum : ℤ) : ℝ) := by
  unfold ALS.sumTerms
  calc |(l.map fun t => (t.2 : ℝ) * v t.1).sum|
      ≤ ((l.map fun t => (t.2 : ℝ) * v t.1).map abs).sum := list_abs_sum_le _
    _ ≤ (l.map fun t => ((|t.2| : ℤ) : ℝ)).sum := by
      rw [List.map_map]
      apply List.sum_le_sum
      intro t _
      simp only [Function.comp_apply, abs_mul, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv _)
    _ = _ := by rw [Int.cast_list_sum, List.map_map]; rfl

theorem abs_eval_le (f : ALS.Form) {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (b : ℕ → Bool) :
    |ALS.eval f x b| ≤ (norm1 f : ℝ) := by
  have h1 := abs_sumTerms_le f.1 hx
  have h2 := abs_sumTerms_le f.2.1 (v := ALS.bitVal b) (fun i => by
    unfold ALS.bitVal; split_ifs <;> simp)
  unfold ALS.eval norm1
  push_cast at h1 h2 ⊢
  calc |ALS.sumTerms f.1 x + ALS.sumTerms f.2.1 (ALS.bitVal b) + (f.2.2 : ℝ)|
      ≤ |ALS.sumTerms f.1 x| + |ALS.sumTerms f.2.1 (ALS.bitVal b)| + |(f.2.2 : ℝ)| :=
        abs_add_three _ _ _
    _ ≤ _ := by gcongr

theorem norm1_mapAt_le (I : ALS.Instance) (i : ℕ) :
    ((norm1 (mapAt I i).1 + norm1 (mapAt I i).2 : ℤ) : ℚ) ≤ scale I - 1 := by
  rw [← scale_ge]
  have hs : 0 ≤ (I.2.2.1.map fun m => ((norm1 m.1 : ℚ) + norm1 m.2)).sum :=
    List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨m, _, rfl⟩
      have := norm1_nonneg m.1
      have := norm1_nonneg m.2
      positivity)
  have ht := abs_nonneg (I.2.2.2 : ℚ)
  by_cases hi : i < I.2.2.1.length
  · have hm : mapAt I i ∈ I.2.2.1 := by
      rw [mapAt, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have := List.single_le_sum (l := I.2.2.1.map fun m => ((norm1 m.1 : ℚ) + norm1 m.2))
      (by
        simp only [List.mem_map]
        rintro _ ⟨m, _, rfl⟩
        have := norm1_nonneg m.1
        have := norm1_nonneg m.2
        positivity) _ (List.mem_map.2 ⟨_, hm, rfl⟩)
    push_cast
    linarith
  · rw [mapAt, List.getD_eq_default _ _ (by omega)]
    have h0 : norm1 (([], [], 0) : ALS.Form) = 0 := rfl
    show ((norm1 ([], [], 0) + norm1 ([], [], 0) : ℤ) : ℚ) ≤ _
    rw [h0]
    push_cast
    linarith

theorem sigAt_bounds {σs : List ℚ} (hσ : ∀ σ ∈ σs, 0 < σ ∧ σ ≤ 1 / 10) (i : ℕ) :
    0 < sigAt σs i ∧ sigAt σs i ≤ 1 / 10 := by
  rw [sigAt, List.getD_eq_getElem?_getD]
  rcases h : σs.tail[i]? with _ | σ
  · norm_num
  · exact hσ σ (List.mem_of_mem_tail (List.mem_of_getElem? h))

theorem kap_le {σ : ℚ} (h0 : 0 < σ) (h1 : σ ≤ 1 / 10) : kap σ ≤ 2 := by
  unfold kap
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem mu_le {I : ALS.Instance} {σs : List ℚ} (h0 : 0 < sig0 σs) (h1 : sig0 σs ≤ 1 / 10) :
    mu I σs * (4 * I.2.2.1.length + 4) ≤ 2 := by
  unfold mu
  rw [div_mul_cancel₀ _ (by positivity)]
  exact kap_le h0 h1

/-! ## The solution of `gen` built from a solution of `I` -/

/-- The vector of the map `i`, divided by `Λ`, as a complex number. -/
noncomputable def vec (I : ALS.Instance) (x : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℂ :=
  ⟨ALS.eval (mapAt I i).1 x b / scale I, ALS.eval (mapAt I i).2 x b / scale I⟩

/-- Its length. -/
noncomputable def rhoA (I : ALS.Instance) (x : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℝ :=
  ‖vec I x b i‖

/-- Its angle. -/
noncomputable def angA (I : ALS.Instance) (x : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℝ :=
  (vec I x b i).arg

/-- The output `X` of the map `i`. -/
noncomputable def Xa (I : ALS.Instance) (σs : List ℚ) (x : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℝ :=
  xv (sigAt σs i) (mu I σs) (rhoA I x b i) (angA I x b i)

/-- The output `Y` of the map `i`. -/
noncomputable def Ya (I : ALS.Instance) (σs : List ℚ) (x : ℕ → ℝ) (b : ℕ → Bool) (i : ℕ) : ℝ :=
  yv (sigAt σs i) (mu I σs) (rhoA I x b i) (angA I x b i)

/-- The balancing variable. -/
noncomputable def Wa (I : ALS.Instance) (σs : List ℚ) (x : ℕ → ℝ) (b : ℕ → Bool) : ℝ :=
  (2 * I.2.2.1.length * mu I σs -
    ((List.range I.2.2.1.length).map fun i => Xa I σs x b i + Ya I σs x b i).sum) / kap (sig0 σs)

/-- The real variables of the solution of `gen`. -/
noncomputable def solZ (I : ALS.Instance) (σs : List ℚ) (x : ℕ → ℝ) (b : ℕ → Bool) (n : ℕ) : ℝ :=
  if n % 2 = 0 then x (n / 2)
  else if n / 2 % 4 = 0 then
    uv (rhoA I x b (n / 2 / 4).unpair.1) (angA I x b (n / 2 / 4).unpair.1)
      ((n / 2 / 4).unpair.2 / 2) ((n / 2 / 4).unpair.2 % 2)
  else if n / 2 % 4 = 1 then Xa I σs x b (n / 2 / 4)
  else if n / 2 % 4 = 2 then Ya I σs x b (n / 2 / 4)
  else if n / 2 = 3 then Wa I σs x b
  else 0

/-- The bits of the solution of `gen`. -/
noncomputable def solB (I : ALS.Instance) (x : ℕ → ℝ) (b : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then b (n / 2)
  else decide (greedy (angA I x b (n / 2).unpair.1) (n / 2).unpair.2 < 0)

section values

variable (I : ALS.Instance) (σs : List ℚ) (x : ℕ → ℝ) (b : ℕ → Bool)

theorem solZ_even (j : ℕ) : solZ I σs x b (2 * j) = x j := by
  simp only [solZ]
  rw [if_pos (by omega)]
  congr 1
  omega

theorem solZ_u (i k e : ℕ) (he : e < 2) :
    solZ I σs x b (uIdx i k e) = uv (rhoA I x b i) (angA I x b i) k e := by
  have h2 : uIdx i k e / 2 = 4 * Nat.pair i (2 * k + e) := by unfold uIdx; omega
  have h4 : 4 * Nat.pair i (2 * k + e) / 4 = Nat.pair i (2 * k + e) := by omega
  simp only [solZ]
  rw [if_neg (by unfold uIdx; omega), h2, if_pos (by omega), h4, Nat.unpair_pair]
  congr 2 <;> omega

theorem solZ_x (i : ℕ) : solZ I σs x b (xIdx i) = Xa I σs x b i := by
  have h2 : xIdx i / 2 = 4 * i + 1 := by unfold xIdx; omega
  simp only [solZ]
  rw [if_neg (by unfold xIdx; omega), h2, if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem solZ_y (i : ℕ) : solZ I σs x b (yIdx i) = Ya I σs x b i := by
  have h2 : yIdx i / 2 = 4 * i + 2 := by unfold yIdx; omega
  simp only [solZ]
  rw [if_neg (by unfold yIdx; omega), h2, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem solZ_w : solZ I σs x b wIdx = Wa I σs x b := by
  simp [solZ, wIdx]

theorem solB_even (j : ℕ) : solB I x b (2 * j) = b j := by
  simp only [solB]
  rw [if_pos (by omega)]
  congr 1
  omega

theorem solB_c (i k : ℕ) : solB I x b (cIdx i k) = decide (greedy (angA I x b i) k < 0) := by
  have h2 : cIdx i k / 2 = Nat.pair i k := by unfold cIdx; omega
  simp only [solB]
  rw [if_neg (by unfold cIdx; omega), h2, Nat.unpair_pair]

theorem rhoA_nonneg (i : ℕ) : 0 ≤ rhoA I x b i := norm_nonneg _

theorem rhoA_eq (i : ℕ) :
    rhoA I x b i =
      ALS.length2 (ALS.eval (mapAt I i).1 x b) (ALS.eval (mapAt I i).2 x b) / scale I := by
  have hΛ : (0 : ℝ) < scale I := by exact_mod_cast scale_pos I
  rw [rhoA, Complex.norm_def, Complex.normSq_apply, ALS.length2]
  simp only [vec]
  rw [show ALS.eval (mapAt I i).1 x b / scale I * (ALS.eval (mapAt I i).1 x b / scale I) +
      ALS.eval (mapAt I i).2 x b / scale I * (ALS.eval (mapAt I i).2 x b / scale I) =
      (ALS.eval (mapAt I i).1 x b ^ 2 + ALS.eval (mapAt I i).2 x b ^ 2) / (scale I : ℝ) ^ 2 by
    field_simp, sqrt_div' _ (by positivity), sqrt_sq hΛ.le]

theorem rhoA_le (hx : ∀ i, |x i| ≤ 1) (i : ℕ) : rhoA I x b i ≤ 1 := by
  have hΛ : (0 : ℝ) < scale I := by exact_mod_cast scale_pos I
  have h1 := abs_eval_le (mapAt I i).1 hx b
  have h2 := abs_eval_le (mapAt I i).2 hx b
  have hn : ((norm1 (mapAt I i).1 : ℤ) : ℝ) + norm1 (mapAt I i).2 ≤ scale I - 1 := by
    have := norm1_mapAt_le I i
    exact_mod_cast this
  rw [rhoA_eq, div_le_one hΛ, ALS.length2]
  set u := ALS.eval (mapAt I i).1 x b
  set v := ALS.eval (mapAt I i).2 x b
  have : √(u ^ 2 + v ^ 2) ≤ |u| + |v| := by
    rw [sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg u, abs_nonneg v, sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u)
      (abs_nonneg v)]
  linarith

theorem angA_abs (i : ℕ) : |angA I x b i| ≤ π :=
  abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

theorem rho_cos (i : ℕ) :
    rhoA I x b i * cos (angA I x b i) = ALS.eval (mapAt I i).1 x b / scale I :=
  Complex.norm_mul_cos_arg (vec I x b i)

theorem rho_sin (i : ℕ) :
    rhoA I x b i * sin (angA I x b i) = ALS.eval (mapAt I i).2 x b / scale I :=
  Complex.norm_mul_sin_arg (vec I x b i)

end values

/-- **Completeness**: a solution of the `ALS` instance gives a solution of the general core. -/
theorem gen_complete (I : ALS.Instance) (σs : List ℚ) (hσ : ∀ σ ∈ σs, 0 < σ ∧ σ ≤ 1 / 10)
    (hne : σs ≠ []) : ALS.yes I → Gen.yes (gen I σs) := by
  rintro ⟨x, hx, b, heq, hineq, hsum⟩
  set h := I.2.2.1.length with hh
  have hσ0 := hσ _ (sig0_mem hne)
  have hμ0 : (0 : ℝ) < mu I σs := by exact_mod_cast mu_pos hσ0.1
  have hμ2 : (mu I σs : ℝ) * (4 * h + 4) ≤ 2 := by exact_mod_cast mu_le hσ0.1 hσ0.2
  have hκ : (0 : ℝ) < kap (sig0 σs) := by
    have := hσ0.1; unfold kap; push_cast; positivity
  have hκμ : (kap (sig0 σs) : ℝ) = mu I σs * (4 * h + 4) := by
    unfold mu; push_cast; field_simp; rfl
  have hΛ : (0 : ℝ) < scale I := by exact_mod_cast scale_pos I
  have hz2 : (fun j => solZ I σs x b (2 * j)) = x := funext (solZ_even I σs x b)
  have hb2 : (fun j => solB I x b (2 * j)) = b := funext (solB_even I x b)
  have hP : ∀ i, (Xa I σs x b i + Ya I σs x b i * ec (sigAt σs i)) ^ 2 +
      (Ya I σs x b i * es (sigAt σs i)) ^ 2 = ((mu I σs : ℝ) * rhoA I x b i) ^ 2 ∧
      0 ≤ Xa I σs x b i ∧ 0 ≤ Ya I σs x b i ∧
      Xa I σs x b i + Ya I σs x b i ≤ 2 * mu I σs * rhoA I x b i := fun i =>
    out_props (sigAt_bounds hσ i).1 (sigAt_bounds hσ i).2 (mu_nonneg I σs)
      (rhoA_nonneg I x b i) (angA_abs I x b i)
  have hXY : ∀ i, Xa I σs x b i + Ya I σs x b i ≤ 2 * mu I σs := fun i => by
    have := (hP i).2.2.2
    have := rhoA_le I x b hx i
    nlinarith [rhoA_nonneg I x b i]
  have hS : ((List.range h).map fun i => Xa I σs x b i + Ya I σs x b i).sum ≤
      2 * h * mu I σs := by
    have := List.sum_le_card_nsmul ((List.range h).map fun i => Xa I σs x b i + Ya I σs x b i)
      (2 * mu I σs) (by
        simp only [List.mem_map]
        rintro _ ⟨i, _, rfl⟩
        exact hXY i)
    simp only [List.length_map, List.length_range, nsmul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ((List.range h).map fun i => Xa I σs x b i + Ya I σs x b i).sum :=
    List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨i, _, rfl⟩
      linarith [(hP i).2.1, (hP i).2.2.1])
  have hW0 : 0 ≤ Wa I σs x b := by
    unfold Wa; apply div_nonneg _ hκ.le; linarith
  have hW1 : Wa I σs x b ≤ 1 := by
    unfold Wa
    rw [div_le_one hκ, hκμ]
    nlinarith
  refine ⟨solZ I σs x b, ?_, solB I x b, ?_, ?_⟩
  · intro n
    unfold solZ
    split_ifs
    · exact hx _
    · have hb := trig_bound (rhoA_nonneg I x b (n / 2 / 4).unpair.1)
        (rhoA_le I x b hx (n / 2 / 4).unpair.1) (greedy (angA I x b (n / 2 / 4).unpair.1) ((n / 2 / 4).unpair.2 / 2))
      unfold uv
      split_ifs
      · exact hb.1
      · exact hb.2
    · have := (hP (n / 2 / 4)).2.1
      have := (hP (n / 2 / 4)).2.2.1
      have := hXY (n / 2 / 4)
      rw [abs_le]; constructor <;> nlinarith
    · have := (hP (n / 2 / 4)).2.1
      have := (hP (n / 2 / 4)).2.2.1
      have := hXY (n / 2 / 4)
      rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> linarith
    · simp
  · intro T hT
    simp only [gen, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hT
    rcases hT with (((⟨f, hf, hT⟩ | ⟨f, hf, rfl⟩) | ⟨i, hi, hT⟩) | hT)
    · refine (Lin.eqs_iff _ _ _).2 ?_ T hT
      rw [form_eval, hz2, hb2, heq f hf]
      simp
    · rw [form_eval, hz2, hb2]
      simpa using hineq f hf
    · refine map_complete (sigAt_bounds hσ i).1 (sigAt_bounds hσ i).2 (mu_nonneg I σs)
        (rhoA_nonneg I x b i) (rhoA_le I x b hx i) (angA_abs I x b i) ?_ ?_
        (fun k e he => solZ_u I σs x b i k e he) (fun k => solB_c I x b i k)
        (solZ_x I σs x b i) (solZ_y I σs x b i) T hT
      · rw [hz2, hb2]; exact rho_cos I x b i
      · rw [hz2, hb2]; exact rho_sin I x b i
    · simp only [balance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with hT | rfl
      · refine (Lin.eqs_iff _ _ _).2 ?_ T hT
        simp only [evalL, List.map_cons, List.sum_cons, xyTerms]
        rw [eval_xyTerms]
        simp only [NF.val_re, solZ_w, solZ_x, solZ_y]
        unfold Wa
        push_cast
        field_simp
        ring
      · simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NF.val_re,
          solZ_w]
        push_cast
        linarith
  · have hmap : ∀ i < h,
        clip (sigAt σs i) (solZ I σs x b (xIdx i)) (solZ I σs x b (yIdx i)) =
          mu I σs / scale I * ALS.length2 (ALS.eval (mapAt I i).1 x b)
            (ALS.eval (mapAt I i).2 x b) - (solZ I σs x b (xIdx i) + solZ I σs x b (yIdx i)) := by
      intro i _
      rw [solZ_x, solZ_y, clip_of_sq (by positivity [rhoA_nonneg I x b i]) (hP i).1, rhoA_eq]
      ring
    have hbal : (kap (sig0 σs) : ℝ) * solZ I σs x b wIdx +
        ((List.range h).map fun i => solZ I σs x b (xIdx i) + solZ I σs x b (yIdx i)).sum =
          2 * h * mu I σs := by
      simp only [solZ_w, solZ_x, solZ_y]
      unfold Wa
      field_simp
      ring
    have hs := clipSum_gen I σs (by nlinarith) (solZ I σs x b) x b (by rw [solZ_w]; exact hW0)
      hbal hmap
    show clipSum (gen I σs).2.1 (solZ I σs x b) ≤
      ((mu I σs * I.2.2.2 / scale I - 2 * I.2.2.1.length * mu I σs : ℚ) : ℝ)
    rw [hs]
    push_cast
    have : (mu I σs : ℝ) / scale I * (I.2.2.1.map fun m => ALS.length2 (ALS.eval m.1 x b)
        (ALS.eval m.2 x b)).sum ≤ (mu I σs : ℝ) / scale I * I.2.2.2 :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have e : (mu I σs : ℝ) * I.2.2.2 / scale I = (mu I σs : ℝ) / scale I * I.2.2.2 := by ring
    linarith

end FromALS

open FromALS

/-! ## Lemma A -/

theorem toCore_WF (I : ALS.Instance) (σs : List ℚ) (hσ : ∀ σ ∈ σs, 0 < σ ∧ σ ≤ 1 / 10)
    (hlen : σs.length = I.2.2.1.length + 1) : WF (toCore I σs) := by
  have hne : σs ≠ [] := by intro h; simp [h] at hlen
  have hσ0 := hσ _ (sig0_mem hne)
  apply NF.nf_WF
  · intro o ho
    simp only [gen, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨i, _, rfl⟩
    · exact hσ0
    · exact sigAt_bounds hσ i
  · have hΛ := scale_pos I
    have hT : |(I.2.2.2 : ℚ)| ≤ scale I := by
      rw [← scale_ge]
      have : 0 ≤ (I.2.2.1.map fun m => ((norm1 m.1 : ℚ) + norm1 m.2)).sum :=
        List.sum_nonneg (by
          simp only [List.mem_map]
          rintro _ ⟨m, _, rfl⟩
          have := norm1_nonneg m.1
          have := norm1_nonneg m.2
          positivity)
      linarith
    have hq : |(I.2.2.2 : ℚ) / scale I| ≤ 1 := by
      rw [abs_div, abs_of_pos hΛ, div_le_one hΛ]; exact hT
    have hμ := mu_nonneg I σs
    have hμ2 := mu_le (I := I) hσ0.1 hσ0.2
    have e : (gen I σs).2.2 = mu I σs * ((I.2.2.2 : ℚ) / scale I) -
        2 * I.2.2.1.length * mu I σs := by
      simp only [gen]; ring
    rw [e]
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    have hl : (0 : ℚ) ≤ I.2.2.1.length := by positivity
    rw [abs_le]
    constructor <;> nlinarith

theorem toCore_angles (I : ALS.Instance) (σs : List ℚ)
    (hlen : σs.length = I.2.2.1.length + 1) :
    (toCore I σs).2.1.map (fun o => o.2.2) = σs := by
  rw [toCore, NF.nf_angles]
  cases σs with
  | nil => simp at hlen
  | cons σ rest =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [gen, List.map_cons, List.map_map, Function.comp_def, sig0, List.headD_cons]
    congr 1
    simp only [sigAt, List.tail_cons]
    rw [← hlen]
    exact (map_range_getD rest (1 / 10) id).trans (List.map_id rest)

theorem toCore_correct (I : ALS.Instance) (σs : List ℚ) (hσ : ∀ σ ∈ σs, 0 < σ ∧ σ ≤ 1 / 10)
    (hlen : σs.length = I.2.2.1.length + 1) : ALS.yes I ↔ Core.yes (toCore I σs) := by
  have hne : σs ≠ [] := by intro h; simp [h] at hlen
  rw [toCore, NF.nf_yes]
  · exact ⟨gen_complete I σs hσ hne, gen_sound I σs hσ hne⟩
  · intro o ho z β hT
    simp only [gen, List.mem_cons, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨i, hi, rfl⟩
    · have := hT ([(Var.re wIdx, -1)], 0) (mem_gen_bal (by simp [balance]))
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NF.val_re] at this
      push_cast at this
      constructor <;> linarith
    · have hX := hT ([(Var.re (xIdx i), -1)], 0) (mem_gen_map hi (by simp [mapTests]))
      have hY := hT ([(Var.re (yIdx i), -1)], 0) (mem_gen_map hi (by simp [mapTests]))
      simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, NF.val_re] at hX hY
      push_cast at hX hY
      constructor <;> linarith

end Hull.Core

#print axioms Hull.Core.toCore_correct
#print axioms Hull.Core.toCore_WF
#print axioms Hull.Core.toCore_angles
