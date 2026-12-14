import Cham.Lock

/-!
# Local facts about tilings by convex polygons

Pieces are finitely many closed sets; some are given by real half-planes `q.1 ⬝ᵥ y ≤ q.2`.
If an open half-disk next to a point is covered by pieces, one piece contains the point and a
short segment from it in any direction not pointing outward (`exists_ray`). If such a piece has
interior disjoint from a piece containing the opposite half-disk, it has a constraint with the
opposite normal, active at the point (`exists_opposite`).
-/

namespace Hull.Cham

open Set Matrix Filter Topology

noncomputable section

/-- A real half-plane description. -/
abbrev RRep := List (P × ℝ)

/-- The set described by real half-planes. -/
def HSet (L : RRep) : Set P := {y | ∀ q ∈ L, q.1 ⬝ᵥ y ≤ q.2}

theorem convex_hSet (L : RRep) : Convex ℝ (HSet L) := by
  intro x hx y hy a b ha hb hab q hq
  have h1 := hx q hq; have h2 := hy q hq
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * (q.1 ⬝ᵥ x) + b * (q.1 ⬝ᵥ y) ≤ a * q.2 + b * q.2 := by gcongr
    _ = q.2 := by rw [← add_mul, hab, one_mul]

theorem isClosed_hSet (L : RRep) : IsClosed (HSet L) := by
  simp only [HSet, setOf_forall]
  exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) continuous_const

theorem dot_two (a y : P) : a ⬝ᵥ y = a 0 * y 0 + a 1 * y 1 := by
  simp [dotProduct, Fin.sum_univ_two]

theorem dot_self_pos {n : P} (hn : n ≠ 0) : 0 < n ⬝ᵥ n := by
  rw [dot_two]
  have : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases this with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (n 1)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (n 0)]

theorem abs_dot_le (a y : P) : |a ⬝ᵥ y| ≤ (|a 0| + |a 1|) * ‖y‖ := by
  have h0 : |y 0| ≤ ‖y‖ := by simpa using norm_le_pi_norm y 0
  have h1 : |y 1| ≤ ‖y‖ := by simpa using norm_le_pi_norm y 1
  rw [dot_two]
  calc |a 0 * y 0 + a 1 * y 1| ≤ |a 0| * |y 0| + |a 1| * |y 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |a 0| * ‖y‖ + |a 1| * ‖y‖ := by gcongr
    _ = _ := by ring

/-- **A covered half-disk gives a piece with a short segment.** If an open half-disk on the
side `n` of `x` is covered by closed pieces, then for any `v` not pointing to the other side some
piece contains `x` and `x + s • v` for some `s > 0`. -/
theorem exists_ray {ι : Type*} [Finite ι] (S : ι → Set P) (hcl : ∀ k, IsClosed (S k))
    (Q : ι → Prop) {x n v : P} {δ : ℝ} (hδ : 0 < δ) (hn : n ≠ 0) (hv : 0 ≤ n ⬝ᵥ v)
    (hcov : ∀ y, ‖y - x‖ < δ → 0 < n ⬝ᵥ (y - x) → ∃ k, Q k ∧ y ∈ S k) :
    ∃ k, Q k ∧ x ∈ S k ∧ ∃ s : ℝ, 0 < s ∧ x + s • v ∈ S k := by
  set C := ⋃ k ∈ {k | Q k}, S k with hCdef
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun k _ => hcl k
  set s₀ := δ / (2 * (‖v‖ + 1)) with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  have hs₀v : s₀ * ‖v‖ < δ / 2 := by
    rw [hs₀def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  have hnn := dot_self_pos hn
  have hmem : ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → x + s • v ∈ C := by
    intro s hs0 hs1
    have hlim : Tendsto (fun ε : ℝ => x + s • v + ε • n) (𝓝[>] 0) (𝓝 (x + s • v)) := by
      have : Tendsto (fun ε : ℝ => x + s • v + ε • n) (𝓝 0) (𝓝 (x + s • v + (0 : ℝ) • n)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine hC.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (2 * (‖n‖ + 1)) by positivity)] with ε hε
    have e : x + s • v + ε • n - x = s • v + ε • n := by abel
    have hnorm : ‖x + s • v + ε • n - x‖ < δ := by
      rw [e]
      have h1 : ‖s • v‖ ≤ s₀ * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; gcongr
      have h2 : ‖ε • n‖ < δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1]
        have := hε.2
        rw [lt_div_iff₀ (by positivity)] at this
        nlinarith [norm_nonneg n]
      linarith [norm_add_le (s • v) (ε • n)]
    have hdot : 0 < n ⬝ᵥ (x + s • v + ε • n - x) := by
      rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have := hε.1
      nlinarith
    obtain ⟨k, hk, hy⟩ := hcov _ hnorm hdot
    exact mem_biUnion (x := k) hk hy
  have hseq : ∀ m : ℕ, ∃ k, Q k ∧ x + (s₀ / (m + 2)) • v ∈ S k := fun m => by
    have h := hmem (s₀ / (m + 2)) (by positivity)
      (div_le_self hs₀.le (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith))
    simp only [hCdef, mem_iUnion, mem_setOf_eq, exists_prop] at h
    exact h
  choose f hfQ hf using hseq
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber f
  have hk : (f ⁻¹' {k}).Infinite := Set.infinite_coe_iff.1 hk
  obtain ⟨m0, hm0⟩ := hk.nonempty
  have hm0' : f m0 = k := hm0
  refine ⟨k, hm0' ▸ hfQ m0, ?_, s₀ / (m0 + 2), by positivity, hm0' ▸ hf m0⟩
  rw [← (hcl k).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm, hmlt⟩ := hk.exists_gt ⌈s₀ * ‖v‖ / ε⌉₊
  have hm' : f m = k := hm
  refine ⟨_, hm' ▸ hf m, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have h1 : s₀ * ‖v‖ / ε < m := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hmlt)
  rw [div_lt_iff₀ hε] at h1
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- In the plane, two vectors orthogonal to the same nonzero vector are parallel. -/
theorem parallel_of_perp {a n v : P} (hv : v ≠ 0) (hn : n ≠ 0) (ha : a ⬝ᵥ v = 0)
    (hnv : n ⬝ᵥ v = 0) : a = ((a ⬝ᵥ n) / (n ⬝ᵥ n)) • n := by
  have hnn := dot_self_pos hn
  rw [dot_two] at ha hnv
  have hcross : a 0 * n 1 - a 1 * n 0 = 0 := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
      rw [h0, mul_zero, zero_add] at ha hnv
      have ha1 : a 1 = 0 := by
        rcases mul_eq_zero.1 ha with h | h
        · exact h
        · exact absurd h h1
      have hn1 : n 1 = 0 := by
        rcases mul_eq_zero.1 hnv with h | h
        · exact h
        · exact absurd h h1
      rw [ha1, hn1]; ring
    · have e1 : a 0 = -(a 1 * v 1) / v 0 := by field_simp; linarith
      have e2 : n 0 = -(n 1 * v 1) / v 0 := by field_simp; linarith
      rw [e1, e2]; field_simp; ring
  rw [dot_two] at hnn
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, dot_two]
    rw [div_mul_eq_mul_div, eq_div_iff hnn.ne']
    linear_combination (n 1) * hcross
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, dot_two]
    rw [div_mul_eq_mul_div, eq_div_iff hnn.ne']
    linear_combination (-(n 0)) * hcross

/-- **A neighbour across a facet has the opposite normal.** Let the open half-disk on the side
`-n` of `x` lie in `A`, and let a piece given by half-planes, with interior disjoint from that
of `A`, contain `x` and `x + s • v` with `v` along the facet. Then one of its constraints has a
normal that is a negative multiple of `n` and is active at `x`. -/
theorem exists_opposite {L : RRep} {A : Set P}
    (hAB : Disjoint (interior A) (interior (HSet L))) {x n v : P} {δ s : ℝ} (hδ : 0 < δ)
    (hs : 0 < s) (hn : n ≠ 0) (hv : v ≠ 0) (hnv : n ⬝ᵥ v = 0)
    (hD : ∀ y, ‖y - x‖ < δ → n ⬝ᵥ (y - x) < 0 → y ∈ A) (hx : x ∈ HSet L)
    (hxs : x + s • v ∈ HSet L) :
    ∃ q ∈ L, ∃ μ : ℝ, 0 < μ ∧ q.1 = (-μ) • n ∧ q.1 ⬝ᵥ x = q.2 := by
  by_contra hno
  push Not at hno
  have hnn := dot_self_pos hn
  set s' := min s (δ / (2 * (‖v‖ + 1))) with hs'def
  have hs' : 0 < s' := lt_min hs (by positivity)
  have hs'v : s' * ‖v‖ < δ / 2 := by
    have : s' ≤ δ / (2 * (‖v‖ + 1)) := min_le_right _ _
    calc s' * ‖v‖ ≤ δ / (2 * (‖v‖ + 1)) * ‖v‖ := by gcongr
      _ < δ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg v]
  have hxs' : x + s' • v ∈ HSet L := by
    have h := convex_hSet L hx hxs (a := 1 - s' / s) (b := s' / s)
      (by rw [sub_nonneg, div_le_one hs]; exact min_le_left _ _) (by positivity) (by ring)
    convert h using 1
    rw [smul_add, smul_smul, ← add_assoc, ← add_smul, div_mul_cancel₀ _ hs.ne']
    simp
  set z := x + (s' / 2) • v with hzdef
  -- active constraints at `z` have normals `c • n` with `c ≥ 0`
  have hact : ∀ q ∈ L, q.1 ⬝ᵥ z = q.2 → ∃ c : ℝ, 0 ≤ c ∧ q.1 = c • n := by
    intro q hq hz
    have h1 := hx q hq
    have h2 := hxs' q hq
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
    rw [hzdef, dotProduct_add, dotProduct_smul, smul_eq_mul] at hz
    have hqv : q.1 ⬝ᵥ v = 0 := by
      have : 0 ≤ q.1 ⬝ᵥ v := by nlinarith
      have : q.1 ⬝ᵥ v ≤ 0 := by nlinarith
      linarith
    have he := parallel_of_perp hv hn hqv hnv
    refine ⟨_, ?_, he⟩
    by_contra hc
    push Not at hc
    refine hno q hq (-((q.1 ⬝ᵥ n) / (n ⬝ᵥ n))) (by linarith) (by rw [neg_neg]; exact he) ?_
    rw [hqv, mul_zero, add_zero] at hz
    exact hz
  -- an open set inside the piece
  set O : Set P := {y | ∀ q ∈ L, q.1 ≠ 0 → q.1 ⬝ᵥ y < q.2} with hOdef
  have hO : IsOpen O := by
    simp only [hOdef, setOf_forall]
    exact (List.finite_toSet L).isOpen_biInter fun q _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hOsub : O ⊆ HSet L := by
    intro y hy q hq
    by_cases h0 : q.1 = 0
    · have := hx q hq
      rw [h0, zero_dotProduct] at this ⊢
      exact this
    · exact (hy q hq h0).le
  -- the open half-disk lies in the interior of `A`
  set D : Set P := {y | ‖y - x‖ < δ} ∩ {y | n ⬝ᵥ (y - x) < 0} with hDdef
  have hDo : IsOpen D := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hDA : D ⊆ interior A := interior_maximal (fun y hy => hD y hy.1 hy.2) hDo
  -- the point `z - ε • n` for small `ε`
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z - ε • n ∈ O ∧ z - ε • n ∈ D := by
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * ‖n‖ < δ / 2 := by
      have : Tendsto (fun ε : ℝ => ε * ‖n‖) (𝓝[>] 0) (𝓝 (0 * ‖n‖)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have hcons : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ L, q.1 ≠ 0 → q.1 ⬝ᵥ (z - ε • n) < q.2 := by
      refine (List.finite_toSet L).eventually_all.2 fun q hq => ?_
      by_cases hz : q.1 ⬝ᵥ z = q.2
      · obtain ⟨c, hc, he⟩ := hact q hq hz
        filter_upwards [hpos] with ε hε h0
        have hc0 : 0 < c := by
          rcases hc.lt_or_eq with h | h
          · exact h
          · exact absurd (by rw [he, ← h, zero_smul]) h0
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hz, he, smul_dotProduct, smul_eq_mul]
        nlinarith [mul_pos hε (mul_pos hc0 hnn)]
      · have hlt : q.1 ⬝ᵥ z < q.2 := lt_of_le_of_ne (by
          have := convex_hSet L hx hxs' (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
            (by norm_num)
          have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + s' • v) = z := by
            rw [hzdef]; module
          rw [e] at this
          exact this q hq) hz
        have : Tendsto (fun ε : ℝ => q.1 ⬝ᵥ (z - ε • n)) (𝓝[>] 0) (𝓝 (q.1 ⬝ᵥ (z - (0 : ℝ) • n))) :=
          ((by fun_prop : Continuous fun ε : ℝ => q.1 ⬝ᵥ (z - ε • n)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        rw [zero_smul, sub_zero] at this
        filter_upwards [this.eventually (gt_mem_nhds hlt)] with ε hε _
        exact hε
    filter_upwards [hpos, hsmall, hcons] with ε hε h1 h2
    refine ⟨h2, ?_, ?_⟩
    · show ‖z - ε • n - x‖ < δ
      have e : z - ε • n - x = (s' / 2) • v - ε • n := by rw [hzdef]; abel
      rw [e]
      have : ‖(s' / 2) • v‖ ≤ s' * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [norm_nonneg v]
      have : ‖ε • n‖ = ε * ‖n‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      linarith [norm_sub_le ((s' / 2) • v) (ε • n)]
    · show n ⬝ᵥ (z - ε • n - x) < 0
      have e : z - ε • n - x = (s' / 2) • v - ε • n := by rw [hzdef]; abel
      rw [e, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnv]
      nlinarith [mul_pos hε hnn]
  obtain ⟨ε, hO', hD'⟩ := hev.exists
  exact Set.disjoint_left.1 hAB (hDA hD') (interior_maximal hOsub hO hO')

/-! ## Facets inside a tiling -/

section Tiling

variable {ι : Type*} [Finite ι] (L : ι → RRep)

/-- Pieces with pairwise disjoint interiors. -/
def Disj : Prop := ∀ i j, i ≠ j → Disjoint (interior (HSet (L i))) (interior (HSet (L j)))

/-- The union of the pieces. -/
def Union : Set P := ⋃ k, HSet (L k)

/-- A point on a facet of piece `a` with outward normal `n`: the piece lies on the side `-n`
and contains an open half-disk there. -/
structure OnFacet (a : ι) (x n : P) : Prop where
  ne : n ≠ 0
  side : ∀ y ∈ HSet (L a), n ⬝ᵥ (y - x) ≤ 0
  disk : ∃ δ : ℝ, 0 < δ ∧ ∀ y, ‖y - x‖ < δ → n ⬝ᵥ (y - x) < 0 → y ∈ HSet (L a)

/-- The rotated vector, orthogonal to `n`. -/
def perp (n : P) : P := ![-n 1, n 0]

theorem dot_perp (n : P) : n ⬝ᵥ perp n = 0 := by
  rw [dot_two]; simp [perp]; ring

theorem perp_ne {n : P} (hn : n ≠ 0) : perp n ≠ 0 := by
  intro h
  apply hn
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [perp] at h0 h1
  funext i; fin_cases i <;> simp [h0, h1]

variable {L}

/-- **A facet inside the union meets a facet with the opposite normal.** -/
theorem exists_mate (hd : Disj L) {a : ι} {x n : P} (hf : OnFacet L a x n) {v : P} (hv : v ≠ 0)
    (hnv : n ⬝ᵥ v = 0) {δ : ℝ} (hδ : 0 < δ) (hcov : ∀ y, ‖y - x‖ < δ → y ∈ Union L) :
    ∃ k, k ≠ a ∧ x ∈ HSet (L k) ∧ (∃ s : ℝ, 0 < s ∧ x + s • v ∈ HSet (L k)) ∧
      ∃ q ∈ L k, ∃ μ : ℝ, 0 < μ ∧ q.1 = (-μ) • n ∧ q.1 ⬝ᵥ x = q.2 := by
  obtain ⟨δ', hδ', hD⟩ := hf.disk
  obtain ⟨k, hka, hxk, s, hs, hxs⟩ := exists_ray (fun k => HSet (L k)) (fun k => isClosed_hSet _)
    (fun k => k ≠ a) hδ hf.ne (by rw [hnv]) (fun y hy hny => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov y hy)
      refine ⟨k, fun hka => ?_, hk⟩
      subst hka
      linarith [hf.side y hk])
  obtain ⟨q, hq, μ, hμ, he, hqx⟩ := exists_opposite (hd a k (Ne.symm hka)) hδ' hs hf.ne hv hnv hD
    hxk hxs
  exact ⟨k, hka, hxk, ⟨s, hs, hxs⟩, q, hq, μ, hμ, he, hqx⟩

/-- A point of a facet is interior to a convex union reaching beyond the facet. -/
theorem interior_of_beyond {U : Set P} (hU : Convex ℝ U) {x n : P} {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ y, ‖y - x‖ < δ → n ⬝ᵥ (y - x) < 0 → y ∈ U) {z : P} (hz : z ∈ U)
    (hzn : 0 < n ⬝ᵥ (z - x)) : ∃ δ' : ℝ, 0 < δ' ∧ ∀ y, ‖y - x‖ < δ' → y ∈ U := by
  set D : Set P := {y | ‖y - x‖ < δ} ∩ {y | n ⬝ᵥ (y - x) < 0}
  have hDo : IsOpen D := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hDU : D ⊆ interior U := interior_maximal (fun y hy => hD y hy.1 hy.2) hDo
  set l := δ / (2 * (‖x - z‖ + 1))
  have hl : 0 < l := by positivity
  set y₁ := x + l • (x - z)
  have hy₁ : y₁ ∈ interior U := hDU ⟨by
      show ‖x + l • (x - z) - x‖ < δ
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      have : l * ‖x - z‖ < δ / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg (x - z)]
      linarith, by
      show n ⬝ᵥ (x + l • (x - z) - x) < 0
      rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul, ← neg_sub z x, dotProduct_neg]
      nlinarith⟩
  have hx : x ∈ interior U := by
    refine hU.openSegment_interior_self_subset_interior hy₁ hz ⟨1 / (1 + l), l / (1 + l),
      by positivity, by positivity, by field_simp, ?_⟩
    simp only [y₁]
    rw [smul_add, smul_smul, smul_sub]
    have h1 : 1 / (1 + l) + 1 / (1 + l) * l = 1 := by field_simp
    have e : (1 / (1 + l)) • x + ((1 / (1 + l) * l) • x - (1 / (1 + l) * l) • z) +
        (l / (1 + l)) • z
        = (1 / (1 + l) + 1 / (1 + l) * l) • x + (l / (1 + l) - 1 / (1 + l) * l) • z := by
      rw [add_smul, sub_smul]; abel
    rw [e, h1, one_smul, show l / (1 + l) - 1 / (1 + l) * l = 0 by ring, zero_smul, add_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  exact ⟨ε, hε, fun y hy => interior_subset (hball (by rwa [Metric.mem_ball, dist_eq_norm]))⟩

/-- **A facet without opposite normals is on the boundary**: the union lies on its inner side. -/
theorem side_of_no_mate (hd : Disj L) (hU : Convex ℝ (Union L)) {a : ι} {x n : P}
    (hf : OnFacet L a x n) (hno : ∀ k, k ≠ a → ∀ q ∈ L k, ∀ μ : ℝ, 0 < μ → q.1 ≠ (-μ) • n) :
    ∀ z ∈ Union L, n ⬝ᵥ (z - x) ≤ 0 := by
  intro z hz
  by_contra hzn
  push Not at hzn
  obtain ⟨δ, hδ, hD⟩ := hf.disk
  obtain ⟨δ', hδ', hcov⟩ := interior_of_beyond hU hδ
    (fun y hy hny => mem_iUnion.2 ⟨a, hD y hy hny⟩) hz hzn
  obtain ⟨k, hka, -, -, q, hq, μ, hμ, he, -⟩ :=
    exists_mate hd hf (perp_ne hf.ne) (dot_perp n) hδ' hcov
  exact hno k hka q hq μ hμ he

/-- **A facet with a unique opposite normal lies on its mate.** -/
theorem on_mate (hd : Disj L) {a c : ι} {qc : P × ℝ} {x n : P} (hf : OnFacet L a x n)
    (huniq : ∀ k, k ≠ a → ∀ q ∈ L k, ∀ μ : ℝ, 0 < μ → q.1 = (-μ) • n → k = c ∧ q = qc)
    {δ : ℝ} (hδ : 0 < δ) (hcov : ∀ y, ‖y - x‖ < δ → y ∈ Union L) :
    x ∈ HSet (L c) ∧ qc.1 ⬝ᵥ x = qc.2 := by
  obtain ⟨k, hka, hxk, -, q, hq, μ, hμ, he, hqx⟩ :=
    exists_mate hd hf (perp_ne hf.ne) (dot_perp n) hδ hcov
  obtain ⟨rfl, rfl⟩ := huniq k hka q hq μ hμ he
  exact ⟨hxk, hqx⟩

end Tiling

/-! ## Horizontal slices -/

/-- The horizontal slice of a set at height `h`. -/
def slice (X : Set P) (h : ℝ) : Set ℝ := {s | (![s, h] : P) ∈ X}

theorem interior_empty_of_flat {X : Set P} {h : ℝ} (hX : X ⊆ {y | y 1 = h}) :
    interior X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have h1 : y + (ε / 2) • (![0, 1] : P) ∈ X := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have : ‖(![0, 1] : P)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun c => by
      fin_cases c <;> simp
    nlinarith))
  have h2 := hX h1
  have h3 := hX (interior_subset hy)
  simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
  simp at h2
  linarith

theorem vec2_eq (y : P) : (![y 0, y 1] : P) = y := by
  funext i; fin_cases i <;> rfl

/-- An interior point of the top slice of a piece is on its top facet. -/
theorem onFacet_top {ι : Type*} (L : ι → RRep) {k : ι} {h s : ℝ}
    (hne : (interior (HSet (L k))).Nonempty) (htop : ∀ y ∈ HSet (L k), y 1 ≤ h)
    (hs : s ∈ interior (slice (HSet (L k)) h)) : OnFacet L k ![s, h] ![0, 1] := by
  have hn : (![0, 1] : P) ≠ 0 := fun e => by simpa using congrFun e 1
  have hdot : ∀ y : P, (![0, 1] : P) ⬝ᵥ (y - ![s, h]) = y 1 - h := fun y => by
    rw [dot_two]; simp
  refine ⟨hn, fun y hy => by rw [hdot]; linarith [htop y hy], ?_⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 isOpen_interior s hs
  have hseg : ∀ t, |t - s| < ε → (![t, h] : P) ∈ HSet (L k) := fun t ht =>
    (interior_subset (s := slice (HSet (L k)) h) (hεs (by rwa [Metric.mem_ball, Real.dist_eq]) :
      t ∈ interior (slice (HSet (L k)) h)) : t ∈ slice (HSet (L k)) h)
  have hx : (![s, h] : P) ∈ HSet (L k) := hseg s (by simpa using hε)
  -- active constraints have normals `(0, c)` with `c ≥ 0`
  have hact : ∀ q ∈ L k, q.1 ⬝ᵥ ![s, h] = q.2 → q.1 0 = 0 ∧ 0 ≤ q.1 1 := by
    intro q hq he
    have h1 := hseg (s + ε / 2) (by rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith) q hq
    have h2 := hseg (s - ε / 2) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith) q hq
    rw [dot_two] at h1 h2 he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 he
    have hq0 : q.1 0 = 0 := by nlinarith
    refine ⟨hq0, ?_⟩
    by_contra hneg
    push Not at hneg
    apply (Set.nonempty_iff_ne_empty.1 hne)
    refine interior_empty_of_flat (h := h) fun y hy => ?_
    have := hy q hq
    rw [dot_two, hq0, zero_mul, zero_add] at this
    rw [hq0, zero_mul, zero_add] at he
    have hy1 := htop y hy
    show y 1 = h
    nlinarith
  -- inactive constraints stay strict nearby
  have hev : ∀ᶠ y in 𝓝 (![s, h] : P), ∀ q ∈ L k, q.1 ⬝ᵥ ![s, h] < q.2 → q.1 ⬝ᵥ y < q.2 := by
    refine (List.finite_toSet (L k)).eventually_all.2 fun q _ => ?_
    by_cases hq : q.1 ⬝ᵥ ![s, h] < q.2
    · filter_upwards [((by fun_prop : Continuous fun y : P => q.1 ⬝ᵥ y).tendsto _).eventually
        (gt_mem_nhds hq)] with y hy _ using hy
    · exact Eventually.of_forall fun y h' => absurd h' hq
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun y hy hny => fun q hq => ?_⟩
  rw [hdot] at hny
  by_cases hlt : q.1 ⬝ᵥ ![s, h] < q.2
  · exact (hball (by rwa [dist_eq_norm]) q hq hlt).le
  · have he : q.1 ⬝ᵥ ![s, h] = q.2 := le_antisymm (hx q hq) (not_lt.1 hlt)
    obtain ⟨h0, h1⟩ := hact q hq he
    rw [dot_two, h0, zero_mul, zero_add]
    rw [dot_two, h0, zero_mul, zero_add] at he
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at he
    rw [← he]
    exact mul_le_mul_of_nonneg_left (by linarith) h1

theorem convex_slice {X : Set P} (hX : Convex ℝ X) (h : ℝ) : Convex ℝ (slice X h) := by
  intro a ha b hb θ φ hθ hφ hθφ
  have := hX ha hb hθ hφ hθφ
  show (![θ • a + φ • b, h] : P) ∈ X
  convert this using 1
  funext i; fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hθφ, one_mul]

theorem volume_interior_eq {C : Set ℝ} (hC : Convex ℝ C) :
    MeasureTheory.volume (interior C) = MeasureTheory.volume C := by
  refine le_antisymm (MeasureTheory.measure_mono interior_subset) ?_
  calc MeasureTheory.volume C ≤ MeasureTheory.volume (interior C ∪ frontier C) :=
        MeasureTheory.measure_mono fun x hx => by
          by_cases h : x ∈ interior C
          · exact Or.inl h
          · exact Or.inr ⟨subset_closure hx, h⟩
    _ ≤ MeasureTheory.volume (interior C) + MeasureTheory.volume (frontier C) :=
        MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume (interior C) := by
        rw [hC.addHaar_frontier MeasureTheory.volume, add_zero]

section Cancel

variable {ι : Type*} [Fintype ι] {L : ι → RRep}

omit [Fintype ι] in
/-- The top slices at a common height have disjoint interiors. -/
theorem disjoint_top_slices (hd : Disj L) (hne : ∀ k, (interior (HSet (L k))).Nonempty)
    {h : ℝ} {k k' : ι} (hkk : k ≠ k') (hk : ∀ y ∈ HSet (L k), y 1 ≤ h)
    (hk' : ∀ y ∈ HSet (L k'), y 1 ≤ h) :
    Disjoint (interior (slice (HSet (L k)) h)) (interior (slice (HSet (L k')) h)) := by
  rw [Set.disjoint_left]
  intro s hs hs'
  obtain ⟨_, -, ⟨δ, hδ, hD⟩⟩ := onFacet_top L (hne k) hk hs
  obtain ⟨_, -, ⟨δ', hδ', hD'⟩⟩ := onFacet_top L (hne k') hk' hs'
  set D : Set P := {y | ‖y - ![s, h]‖ < min δ δ'} ∩ {y | (![0, 1] : P) ⬝ᵥ (y - ![s, h]) < 0}
  have hDo : IsOpen D := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have h1 : D ⊆ interior (HSet (L k)) := interior_maximal
    (fun y hy => hD y (lt_of_lt_of_le hy.1 (min_le_left _ _)) hy.2) hDo
  have h2 : D ⊆ interior (HSet (L k')) := interior_maximal
    (fun y hy => hD' y (lt_of_lt_of_le hy.1 (min_le_right _ _)) hy.2) hDo
  set e := min δ δ' / 2
  have he : 0 < e := by positivity
  have hmem : (![s, h - e] : P) ∈ D := by
    constructor
    · show ‖(![s, h - e] : P) - ![s, h]‖ < min δ δ'
      have : (![s, h - e] : P) - ![s, h] = ![0, -e] := by
        funext i; fin_cases i <;> simp
      rw [this]
      have : ‖(![0, -e] : P)‖ ≤ e := (pi_norm_le_iff_of_nonneg he.le).2 fun c => by
        fin_cases c <;> simp [abs_of_pos he, he.le]
      have : e < min δ δ' := by simp only [e]; linarith [lt_min hδ hδ']
      linarith
    · show (![0, 1] : P) ⬝ᵥ ((![s, h - e] : P) - ![s, h]) < 0
      rw [dot_two]; simp; linarith
  exact Set.disjoint_left.1 (hd k k' hkk) (h1 hmem) (h2 hmem)

/-- The total length of the top slices at height `h` is the measure of their union. -/
theorem sum_top_slices (hd : Disj L) (hne : ∀ k, (interior (HSet (L k))).Nonempty)
    (top : ι → ℝ) (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (h : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => top k = h), MeasureTheory.volume (slice (HSet (L k)) h) =
      MeasureTheory.volume (⋃ k ∈ Finset.univ.filter (fun k => top k = h),
        interior (slice (HSet (L k)) h)) := by
  rw [MeasureTheory.measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact (volume_interior_eq (convex_slice (convex_hSet _) h)).symm
  · intro k hk k' hk' hkk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hk hk'
    exact disjoint_top_slices hd hne hkk (hk ▸ htop k) (hk' ▸ htop k')
  · exact fun k _ => isOpen_interior.measurableSet

/-- **At an interior height, top slices are covered by bottom slices.** -/
theorem height_le (hd : Disj L) (hU : Convex ℝ (Union L))
    (hne : ∀ k, (interior (HSet (L k))).Nonempty) (top bot : ι → ℝ)
    (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1)
    (hbot' : ∀ k, ∃ y ∈ HSet (L k), y 1 = bot k) {h : ℝ} (habove : ∃ z ∈ Union L, h < z 1) :
    ∑ k ∈ Finset.univ.filter (fun k => top k = h), MeasureTheory.volume (slice (HSet (L k)) h) ≤
      ∑ k ∈ Finset.univ.filter (fun k => bot k = h), MeasureTheory.volume (slice (HSet (L k)) h) := by
  rw [sum_top_slices hd hne top htop h]
  refine (MeasureTheory.measure_mono ?_).trans (MeasureTheory.measure_biUnion_finset_le _ _)
  intro s hs
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hs ⊢
  obtain ⟨k, hk, hs⟩ := hs
  have hf := onFacet_top L (hne k) (hk ▸ htop k) hs
  obtain ⟨δ, hδ, hD⟩ := hf.disk
  obtain ⟨z, hz, hzh⟩ := habove
  have hdot : ∀ y : P, (![0, 1] : P) ⬝ᵥ (y - ![s, h]) = y 1 - h := fun y => by
    rw [dot_two]; simp
  obtain ⟨δ', hδ', hcov⟩ := interior_of_beyond hU hδ
    (fun y hy hny => mem_iUnion.2 ⟨k, hD y hy hny⟩) hz (by rw [hdot]; linarith)
  have hv : (![1, 0] : P) ≠ 0 := fun e => by simpa using congrFun e 0
  obtain ⟨k', -, hxk', -, q, hq, μ, hμ, he, hqx⟩ :=
    exists_mate hd hf hv (by rw [dot_two]; simp) hδ' hcov
  refine ⟨k', ?_, hxk'⟩
  -- the piece `k'` lies above height `h`
  have habove' : ∀ y ∈ HSet (L k'), h ≤ y 1 := by
    intro y hy
    have h1 := hy q hq
    rw [← hqx, he, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, dot_two,
      dot_two] at h1
    simp at h1
    nlinarith
  obtain ⟨y, hy, hyb⟩ := hbot' k'
  have := hbot k' _ hxk'
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  linarith [habove' y hy]

/-- **Horizontal cancellation.** The top facets minus the bottom facets of the pieces are at most
the top slice of the union. -/
theorem horizontal_cancel (hd : Disj L) (hU : Convex ℝ (Union L))
    (hne : ∀ k, (interior (HSet (L k))).Nonempty) (top bot : ι → ℝ)
    (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (htop' : ∀ k, ∃ y ∈ HSet (L k), y 1 = top k)
    (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1) (hbot' : ∀ k, ∃ y ∈ HSet (L k), y 1 = bot k)
    (Y : ℝ) (hY : ∀ k, top k ≤ Y) (hY' : ∃ k, top k = Y) :
    ∑ k, MeasureTheory.volume (slice (HSet (L k)) (top k)) ≤
      ∑ k, MeasureTheory.volume (slice (HSet (L k)) (bot k)) +
        MeasureTheory.volume (slice (Union L) Y) := by
  classical
  set T := Finset.univ.image top
  set f : ι → ENNReal := fun k => MeasureTheory.volume (slice (HSet (L k)) (bot k))
  set V := MeasureTheory.volume (slice (Union L) Y)
  rw [← Finset.sum_fiberwise_of_maps_to (g := top) (t := T)
    (fun k _ => Finset.mem_image_of_mem top (Finset.mem_univ k))]
  have hterm : ∀ h ∈ T, ∑ k ∈ Finset.univ.filter (fun k => top k = h),
      MeasureTheory.volume (slice (HSet (L k)) (top k)) ≤
      (∑ k ∈ Finset.univ.filter (fun k => bot k = h), f k) + (if h = Y then V else 0) := by
    intro h hh
    have e1 : ∑ k ∈ Finset.univ.filter (fun k => top k = h),
        MeasureTheory.volume (slice (HSet (L k)) (top k)) =
        ∑ k ∈ Finset.univ.filter (fun k => top k = h), MeasureTheory.volume (slice (HSet (L k)) h) :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
    have e2 : ∑ k ∈ Finset.univ.filter (fun k => bot k = h), f k =
        ∑ k ∈ Finset.univ.filter (fun k => bot k = h), MeasureTheory.volume (slice (HSet (L k)) h) :=
      Finset.sum_congr rfl fun k hk => by simp only [f]; rw [(Finset.mem_filter.1 hk).2]
    rw [e1, e2]
    obtain ⟨k₀, -, rfl⟩ := Finset.mem_image.1 hh
    rcases (hY k₀).lt_or_eq with hlt | heq
    · rw [if_neg hlt.ne]
      obtain ⟨kY, hkY⟩ := hY'
      obtain ⟨z, hz, hzY⟩ := htop' kY
      rw [add_zero]
      exact height_le hd hU hne top bot htop hbot hbot'
        ⟨z, mem_iUnion.2 ⟨kY, hz⟩, by rw [hzY, hkY]; exact hlt⟩
    · rw [if_pos heq, heq, sum_top_slices hd hne top htop Y]
      refine (MeasureTheory.measure_mono ?_).trans le_add_self
      intro s hs
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hs
      obtain ⟨k, -, hs⟩ := hs
      have hs' : s ∈ slice (HSet (L k)) Y := interior_subset hs
      exact mem_iUnion.2 ⟨k, hs'⟩
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  gcongr
  · calc ∑ h ∈ T, ∑ k ∈ Finset.univ.filter (fun k => bot k = h), f k
        = ∑ h ∈ T, ∑ k, (if bot k = h then f k else 0) := by
          simp only [Finset.sum_filter]
      _ = ∑ k, ∑ h ∈ T, (if bot k = h then f k else 0) := Finset.sum_comm
      _ = ∑ k, (if bot k ∈ T then f k else 0) := by
          simp only [Finset.sum_ite_eq]
      _ ≤ ∑ k, f k := Finset.sum_le_sum fun k _ => by split_ifs <;> simp
  · rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end Cancel

end

end Hull.Cham
