import CoreNFYes

/-!
# From `ALS` to a general core (steps A1–A3 of Lemma A)

`FromALS.gen I σs` is a general core with the same answer as the `ALS` instance `I`, whose outputs
have the angles `σs = σ₀, σ₁, …, σ_h` (`h` the number of affine maps of `I`). The real variable
`x i` of `I` is the variable `2i`, the bit `b i` is the bit `2i`; fresh variables have odd indices.

* (A1) Each map `A_i = (f, g)` is divided by `Λ = 1 + |T| + ∑ ‖f‖₁ + ‖g‖₁`, so `‖A_i / Λ‖ ≤ 1`.
* (A2) The vector `u₀ = A_i / Λ` goes through `K = stages σ_i` rotation stages
  `u_{k+1} = R(± 2 arctan (3/4)^k) u_k`; the sign is the bit `c(i, k)`, and each of the two
  candidate equations is relaxed by `3` times the other value of the bit (the box bounds all
  differences by `3`). Then `R(-2 arctan σ_i) u_K = X e₀ + Y e(σ_i)` and `X, Y ≥ 0`, scaled by `μ`.
  Every choice of bits is a rotation, so `‖X e₀ + Y e(σ_i)‖ = μ ‖A_i‖ / Λ`; the greedy choice of
  `CoreCone.lean` lands in the cone, so some choice has `X, Y ≥ 0`.
* (A3) The pair `0` balances the sum: `X₀ = Y₀ = W` with `κ W + ∑ (X_i + Y_i) = 2 h μ`, where
  `κ = 4 σ₀² / (1 + σ₀²)` and `clip σ₀ W W = -κ W`. The sum of the clip increments is then
  `μ/Λ · ∑ ‖A_i‖ - 2 h μ`, and the threshold is `μ T / Λ - 2 h μ`.
-/

open Real

namespace Hull.Core

namespace FromALS

/-! ## Variables -/

/-- The coordinate `e` of the vector of the map `i` after `k` rotation stages. -/
def uIdx (i k e : ℕ) : ℕ := 2 * (4 * Nat.pair i (2 * k + e)) + 1

/-- The output `X` of the map `i`. -/
def xIdx (i : ℕ) : ℕ := 2 * (4 * i + 1) + 1

/-- The output `Y` of the map `i`. -/
def yIdx (i : ℕ) : ℕ := 2 * (4 * i + 2) + 1

/-- The balancing variable `W = X₀ = Y₀`. -/
def wIdx : ℕ := 7

/-- The bit choosing the sign of the rotation stage `k` of the map `i`. -/
def cIdx (i k : ℕ) : ℕ := 2 * Nat.pair i k + 1

/-! ## Data -/

/-- The image of an `ALS` form, multiplied by `q`. -/
def form (q : ℚ) (f : ALS.Form) : Lin :=
  (f.1.map (fun t => (Var.re (2 * t.1), q * t.2)) ++
      f.2.1.map (fun t => (Var.bit (2 * t.1), q * t.2)),
    q * f.2.2)

/-- The sum of the absolute values of the coefficients of a form. -/
def norm1 (f : ALS.Form) : ℤ :=
  (f.1.map fun t => |t.2|).sum + (f.2.1.map fun t => |t.2|).sum + |f.2.2|

/-- The scale `Λ`. -/
def scale (I : ALS.Instance) : ℚ :=
  ((1 + |I.2.2.2| + (I.2.2.1.map fun m => norm1 m.1 + norm1 m.2).sum : ℤ) : ℚ)

/-- The decrement `κ = 2 - ‖e₀ + e(σ)‖` of the balancing pair. -/
def kap (σ : ℚ) : ℚ := 4 * σ ^ 2 / (1 + σ ^ 2)

/-- The angle of the balancing pair. -/
def sig0 (σs : List ℚ) : ℚ := σs.headD (1 / 10)

/-- The angle of the map `i`. -/
def sigAt (σs : List ℚ) (i : ℕ) : ℚ := σs.tail.getD i (1 / 10)

/-- The map `i`. -/
def mapAt (I : ALS.Instance) (i : ℕ) : ALS.Form × ALS.Form :=
  I.2.2.1.getD i (([], [], 0), ([], [], 0))

/-- The scale `μ = κ / (4h + 4)` of the outputs. -/
def mu (I : ALS.Instance) (σs : List ℚ) : ℚ := kap (sig0 σs) / (4 * I.2.2.1.length + 4)

/-! ## Tests -/

/-- The rotation stage `k` of the map `i`: `u_{k+1} = R(+φ) u_k` if the bit is one and
`u_{k+1} = R(-φ) u_k` if it is zero, `φ = 2 arctan (3/4)^k`, each relaxed by `3`. -/
def stageTests (i k : ℕ) : List Lin :=
  let C := rc (tq k)
  let S := rs (tq k)
  let a := Var.re (uIdx i k 0)
  let b := Var.re (uIdx i k 1)
  let a' := Var.re (uIdx i (k + 1) 0)
  let b' := Var.re (uIdx i (k + 1) 1)
  let c := Var.bit (cIdx i k)
  [([(a', 1), (a, -C), (b, S), (c, 3)], -3), ([(a', -1), (a, C), (b, -S), (c, 3)], -3),
    ([(b', 1), (a, -S), (b, -C), (c, 3)], -3), ([(b', -1), (a, S), (b, C), (c, 3)], -3),
    ([(a', 1), (a, -C), (b, -S), (c, -3)], 0), ([(a', -1), (a, C), (b, S), (c, -3)], 0),
    ([(b', 1), (a, S), (b, -C), (c, -3)], 0), ([(b', -1), (a, -S), (b, C), (c, -3)], 0)]

/-- The tests of the map `i`: the start `u₀ = (f, g)/Λ`, the rotation stages, the outputs
`μ R(-2 arctan σ) u_K = X e₀ + Y e(σ)` and `X, Y ≥ 0`. -/
def mapTests (Λ μ : ℚ) (i : ℕ) (m : ALS.Form × ALS.Form) (σ : ℚ) : List Lin :=
  Lin.eqs (Lin.add ([(Var.re (uIdx i 0 0), 1)], 0) (form (-1 / Λ) m.1)) ++
    Lin.eqs (Lin.add ([(Var.re (uIdx i 0 1), 1)], 0) (form (-1 / Λ) m.2)) ++
    (List.range (stages σ)).flatMap (stageTests i) ++
    Lin.eqs ([(Var.re (uIdx i (stages σ) 0), μ * rc σ), (Var.re (uIdx i (stages σ) 1), μ * rs σ),
      (Var.re (xIdx i), -1), (Var.re (yIdx i), -ec σ)], 0) ++
    Lin.eqs ([(Var.re (uIdx i (stages σ) 0), -(μ * rs σ)),
      (Var.re (uIdx i (stages σ) 1), μ * rc σ), (Var.re (yIdx i), -es σ)], 0) ++
    [([(Var.re (xIdx i), -1)], 0), ([(Var.re (yIdx i), -1)], 0)]

/-- The terms `∑ X_i + Y_i`. -/
def xyTerms (h : ℕ) : List (Var × ℚ) :=
  (List.range h).flatMap fun i => [(Var.re (xIdx i), 1), (Var.re (yIdx i), 1)]

/-- The balancing tests `κ W + ∑ (X_i + Y_i) = 2 h μ` and `W ≥ 0`. -/
def balance (h : ℕ) (κ μ : ℚ) : List Lin :=
  Lin.eqs ((Var.re wIdx, κ) :: xyTerms h, -(2 * h * μ)) ++ [([(Var.re wIdx, -1)], 0)]

/-- **The general core of an `ALS` instance.** -/
def gen (I : ALS.Instance) (σs : List ℚ) : Gen :=
  ((I.1.flatMap fun f => Lin.eqs (form 1 f)) ++ I.2.1.map (form 1) ++
      (List.range I.2.2.1.length).flatMap
        (fun i => mapTests (scale I) (mu I σs) i (mapAt I i) (sigAt σs i)) ++
      balance I.2.2.1.length (kap (sig0 σs)) (mu I σs),
    (wIdx, wIdx, sig0 σs) ::
      (List.range I.2.2.1.length).map (fun i => (xIdx i, yIdx i, sigAt σs i)),
    mu I σs * I.2.2.2 / scale I - 2 * I.2.2.1.length * mu I σs)

/-! ## Elementary facts -/

theorem scale_ge (I : ALS.Instance) :
    1 + |(I.2.2.2 : ℚ)| + (I.2.2.1.map fun m => ((norm1 m.1 : ℚ) + norm1 m.2)).sum = scale I := by
  simp [scale, Function.comp_def]

theorem norm1_nonneg (f : ALS.Form) : 0 ≤ norm1 f := by
  unfold norm1
  have h1 : 0 ≤ (f.1.map fun t => |t.2|).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
  have h2 : 0 ≤ (f.2.1.map fun t => |t.2|).sum :=
    List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨t, _, rfl⟩; exact abs_nonneg _)
  have := abs_nonneg f.2.2
  omega

theorem scale_pos (I : ALS.Instance) : 0 < scale I := by
  rw [← scale_ge]
  have : 0 ≤ (I.2.2.1.map fun m => ((norm1 m.1 : ℚ) + norm1 m.2)).sum :=
    List.sum_nonneg (by
      simp only [List.mem_map]
      rintro _ ⟨m, _, rfl⟩
      have := norm1_nonneg m.1
      have := norm1_nonneg m.2
      positivity)
  have := abs_nonneg (I.2.2.2 : ℚ)
  linarith

theorem kap_nonneg (σ : ℚ) : 0 ≤ kap σ := by unfold kap; positivity

theorem mu_nonneg (I : ALS.Instance) (σs : List ℚ) : 0 ≤ mu I σs := by
  unfold mu; have := kap_nonneg (sig0 σs); positivity

theorem map_range_getD {α γ : Type*} (l : List α) (d : α) (f : α → γ) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro n h1 _
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

theorem sum_map_sub' (l : List ℕ) (f g : ℕ → ℝ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem form_eval (q : ℚ) (f : ALS.Form) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalL (form q f) z β = q * ALS.eval f (fun j => z (2 * j)) (fun j => β (2 * j)) := by
  have e1 : (f.1.map fun t => ((q * t.2 : ℚ) : ℝ) * val z β (Var.re (2 * t.1))) =
      f.1.map fun t => (q : ℝ) * ((t.2 : ℝ) * z (2 * t.1)) := by
    refine List.map_congr_left (fun t _ => ?_)
    simp only [val]; push_cast; ring
  have e2 : (f.2.1.map fun t => ((q * t.2 : ℚ) : ℝ) * val z β (Var.bit (2 * t.1))) =
      f.2.1.map fun t => (q : ℝ) * ((t.2 : ℝ) * ALS.bitVal (fun j => β (2 * j)) t.1) := by
    refine List.map_congr_left (fun t _ => ?_)
    simp only [val, ALS.bitVal]; push_cast; ring
  simp only [evalL, form, List.map_append, List.map_map, Function.comp_def, List.sum_append]
  rw [e1, e2, List.sum_map_mul_left, List.sum_map_mul_left]
  simp only [ALS.eval, ALS.sumTerms]
  push_cast
  ring

theorem eval_unit (w : Var) (f : Lin) (z : ℕ → ℝ) (β : ℕ → Bool) :
    evalL (Lin.add ([(w, 1)], 0) f) z β = val z β w + evalL f z β := by
  rw [Lin.eval_add]
  simp [evalL]

theorem eval_xyTerms (z : ℕ → ℝ) (β : ℕ → Bool) :
    ∀ l : List ℕ, ((l.flatMap fun i => [(Var.re (xIdx i), (1 : ℚ)), (Var.re (yIdx i), 1)]).map
      fun t => (t.2 : ℝ) * val z β t.1).sum = (l.map fun i => z (xIdx i) + z (yIdx i)).sum
  | [] => by simp
  | i :: l => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, eval_xyTerms z β l]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val, Rat.cast_one]
    ring

/-- The balancing pair: `clip σ W W = -κ W`. -/
theorem clip_diag {σ : ℚ} (h : σ ^ 2 ≤ 1) {W : ℝ} (hW : 0 ≤ W) :
    clip σ W W = -(kap σ : ℝ) * W := by
  have hd : (0 : ℝ) < 1 + (σ : ℝ) ^ 2 := by positivity
  have h' : (σ : ℝ) ^ 2 ≤ 1 := by exact_mod_cast h
  have e : (W + W * (ec σ : ℝ)) ^ 2 + (W * (es σ : ℝ)) ^ 2 =
      (W * (2 * (1 - (σ : ℝ) ^ 2) / (1 + (σ : ℝ) ^ 2))) ^ 2 := by
    push_cast [ec, es]
    field_simp
    ring
  have hn : 0 ≤ W * (2 * (1 - (σ : ℝ) ^ 2) / (1 + (σ : ℝ) ^ 2)) := by
    apply mul_nonneg hW
    apply div_nonneg _ hd.le
    linarith
  unfold clip
  rw [e, sqrt_sq hn]
  push_cast [kap]
  field_simp
  ring

/-- The clip increment of a pair whose vector has length `r`. -/
theorem clip_of_sq {σ : ℚ} {X Y r : ℝ} (hr : 0 ≤ r)
    (h : (X + Y * (ec σ : ℝ)) ^ 2 + (Y * (es σ : ℝ)) ^ 2 = r ^ 2) : clip σ X Y = r - X - Y := by
  unfold clip
  rw [h, sqrt_sq hr]

/-- The sum of the clip increments of `gen`, given the balancing equation and the lengths of the
pairs. -/
theorem clipSum_gen (I : ALS.Instance) (σs : List ℚ) (h0 : sig0 σs ^ 2 ≤ 1) (z x : ℕ → ℝ)
    (b : ℕ → Bool) (hW : 0 ≤ z wIdx)
    (hbal : (kap (sig0 σs) : ℝ) * z wIdx +
      ((List.range I.2.2.1.length).map fun i => z (xIdx i) + z (yIdx i)).sum =
        2 * I.2.2.1.length * mu I σs)
    (hmap : ∀ i < I.2.2.1.length,
      clip (sigAt σs i) (z (xIdx i)) (z (yIdx i)) =
        mu I σs / scale I * ALS.length2 (ALS.eval (mapAt I i).1 x b) (ALS.eval (mapAt I i).2 x b) -
          (z (xIdx i) + z (yIdx i))) :
    clipSum (gen I σs).2.1 z =
      mu I σs / scale I * (I.2.2.1.map fun m => ALS.length2 (ALS.eval m.1 x b)
        (ALS.eval m.2 x b)).sum - 2 * I.2.2.1.length * mu I σs := by
  simp only [clipSum, gen, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  rw [clip_diag h0 hW,
    List.map_congr_left (fun i hi => hmap i (List.mem_range.1 hi)), sum_map_sub',
    List.sum_map_mul_left]
  simp only [mapAt]
  rw [map_range_getD I.2.2.1 _ (fun m => ALS.length2 (ALS.eval m.1 x b) (ALS.eval m.2 x b))]
  linarith

/-! ## Membership in the tests of `gen` -/

theorem mem_gen_eq {I : ALS.Instance} {σs : List ℚ} {f : ALS.Form} (hf : f ∈ I.1) {T : Lin}
    (hT : T ∈ Lin.eqs (form 1 f)) : T ∈ (gen I σs).1 := by
  simp only [gen, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl ⟨f, hf, hT⟩))

theorem mem_gen_ineq {I : ALS.Instance} {σs : List ℚ} {f : ALS.Form} (hf : f ∈ I.2.1) :
    form 1 f ∈ (gen I σs).1 := by
  simp only [gen, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨f, hf, rfl⟩))

theorem mem_gen_map {I : ALS.Instance} {σs : List ℚ} {i : ℕ} (hi : i < I.2.2.1.length) {T : Lin}
    (hT : T ∈ mapTests (scale I) (mu I σs) i (mapAt I i) (sigAt σs i)) : T ∈ (gen I σs).1 := by
  simp only [gen, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, hT⟩)

theorem mem_gen_bal {I : ALS.Instance} {σs : List ℚ} {T : Lin}
    (hT : T ∈ balance I.2.2.1.length (kap (sig0 σs)) (mu I σs)) : T ∈ (gen I σs).1 := by
  simp only [gen, List.mem_append]
  exact Or.inr hT

end FromALS

/-- **Lemma A**: the core of an `ALS` instance with the angles `σs` (`σ₀` for the balancing pair,
then one angle per affine map). -/
def toCore (I : ALS.Instance) (σs : List ℚ) : Instance := nf (FromALS.gen I σs)

end Hull.Core
