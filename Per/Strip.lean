import Cham.Tile

/-!
# Facing edges in a nearly covered strip

An edge `x₀ + u d` (`0 ≤ u ≤ ℓ`) with outward direction `n`, and finitely many closed polygonal
obstacles given by half-planes. Walk from the edge along `n`. At the first obstacle met within
height `t`, some half-plane of that obstacle is entered. If that half-plane is parallel to the edge,
the edge *faces* it there. Otherwise the parameter `u` lies in an interval of length
`t |a·n| / |a·d|` for the entering normal `a`. If no obstacle is met, the whole segment of height
`t` is uncovered. Hence the parameters that do not face a parallel edge have measure at most the
uncovered area of the strip divided by `t |det (d, n)|`, plus `t Λ` per half-plane (`strip`).

This is the strip estimate of `lem:perlock` ("Matching the sloping edges").
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Filter Topology

noncomputable section

variable {ι : Type*} [Fintype ι] (O : ι → RRep)

/-- The point at parameter `u` along the edge and height `s` above it. -/
def pt (x₀ d n : P) (u s : ℝ) : P := x₀ + u • d + s • n

/-- The strip of height `t` over the edge, without the edge itself. -/
def Strip (x₀ d n : P) (ℓ t : ℝ) : Set P :=
  {y | ∃ u ∈ Icc 0 ℓ, ∃ s ∈ Ioc 0 t, y = pt x₀ d n u s}

/-- The union of the obstacles. -/
def Occ : Set P := ⋃ k, HSet (O k)

/-- At `u` the edge faces, within height `t`, a half-plane of an obstacle that is parallel to the
edge and has the opposite facing. -/
def Faces (x₀ d n : P) (t u : ℝ) : Prop :=
  ∃ k, ∃ q ∈ O k, q.1 ⬝ᵥ d = 0 ∧ q.1 ⬝ᵥ n < 0 ∧ ∃ s ∈ Icc 0 t,
    pt x₀ d n u s ∈ HSet (O k) ∧ q.1 ⬝ᵥ pt x₀ d n u s = q.2

theorem dot_pt (a x₀ d n : P) (u s : ℝ) :
    a ⬝ᵥ pt x₀ d n u s = a ⬝ᵥ x₀ + u * (a ⬝ᵥ d) + s * (a ⬝ᵥ n) := by
  simp only [pt, dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem isClosed_occ : IsClosed (Occ O) := isClosed_iUnion_of_finite fun k => isClosed_hSet (O k)

theorem continuous_pt (x₀ d n : P) (u : ℝ) : Continuous (pt x₀ d n u) := by
  unfold pt; fun_prop

/-- **The first obstacle.** If nothing lies just behind the edge and some obstacle is met within
height `t`, then at the first meeting point some half-plane of that obstacle is tight and entered. -/
theorem first_hit {x₀ d n : P} {t u s₀ : ℝ} (hs₀ : 0 < s₀)
    (hbehind : ∀ s ∈ Ioo (-s₀) 0, pt x₀ d n u s ∉ Occ O)
    (hhit : ∃ s ∈ Icc 0 t, pt x₀ d n u s ∈ Occ O) :
    ∃ k, ∃ q ∈ O k, q.1 ⬝ᵥ n < 0 ∧ ∃ s ∈ Icc 0 t,
      pt x₀ d n u s ∈ HSet (O k) ∧ q.1 ⬝ᵥ pt x₀ d n u s = q.2 := by
  set T := {s ∈ Icc (-s₀ / 2) t | pt x₀ d n u s ∈ Occ O} with hT
  have hTc : IsClosed T :=
    isClosed_Icc.inter ((isClosed_occ O).preimage (continuous_pt x₀ d n u))
  obtain ⟨s₁, hs₁, hm₁⟩ := hhit
  have hTne : T.Nonempty := ⟨s₁, ⟨by linarith [hs₁.1], hs₁.2⟩, hm₁⟩
  have hTb : BddBelow T := ⟨-s₀ / 2, fun s hs => hs.1.1⟩
  set s' := sInf T with hs'
  have hmem : s' ∈ T := hTc.csInf_mem hTne hTb
  have hnn : 0 ≤ s' := by
    by_contra hneg
    push Not at hneg
    exact hbehind s' ⟨by linarith [hmem.1.1], hneg⟩ hmem.2
  have hst : s' ≤ t := hmem.1.2
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem.2
  refine ⟨k, ?_⟩
  by_contra hno
  push Not at hno
  -- every tight half-plane is not entered, so the points just before `s'` stay in the obstacle
  have hev : ∀ᶠ s in 𝓝[<] s', pt x₀ d n u s ∈ HSet (O k) := by
    have hall : ∀ q ∈ O k, ∀ᶠ s in 𝓝[<] s', q.1 ⬝ᵥ pt x₀ d n u s ≤ q.2 := by
      intro q hq
      have h0 : q.1 ⬝ᵥ pt x₀ d n u s' ≤ q.2 := hk q hq
      rcases h0.lt_or_eq with hlt | heq
      · have hc : Continuous fun s => q.1 ⬝ᵥ pt x₀ d n u s := by
          simp_rw [dot_pt]; fun_prop
        exact ((hc.tendsto s').eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
          |>.mono fun s hs => hs.le
      · have hn : 0 ≤ q.1 ⬝ᵥ n := by
          by_contra hneg
          push Not at hneg
          exact absurd heq (hno q hq hneg s' ⟨hnn, hst⟩ hk)
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [dot_pt] at heq ⊢
        have : s * (q.1 ⬝ᵥ n) ≤ s' * (q.1 ⬝ᵥ n) := mul_le_mul_of_nonneg_right (le_of_lt hs) hn
        linarith
    have := (Filter.eventually_all_finite (O k).finite_toSet).2 hall
    filter_upwards [this] with s hs q hq using hs q hq
  have hlow : ∀ᶠ s in 𝓝[<] s', -s₀ / 2 < s := by
    have : -s₀ / 2 < s' := by linarith
    exact (eventually_gt_nhds this).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs1, hs2, hs3⟩ := (hev.and (hlow.and self_mem_nhdsWithin)).exists
  have hs3' : s < s' := hs3
  have hsT : s ∈ T := ⟨⟨hs2.le, by linarith⟩, mem_iUnion.2 ⟨k, hs1⟩⟩
  have := csInf_le hTb hsT
  linarith

/-- The parameters at which a non-parallel half-plane is met within height `t`. -/
def Gq (x₀ d n : P) (t : ℝ) (q : P × ℝ) : Set ℝ :=
  {u | ∃ s ∈ Icc 0 t, q.1 ⬝ᵥ pt x₀ d n u s = q.2}

theorem volume_Gq {x₀ d n : P} {t Λ : ℝ} (ht : 0 ≤ t) {q : P × ℝ} (hd : q.1 ⬝ᵥ d ≠ 0)
    (hΛ : |q.1 ⬝ᵥ n| ≤ Λ * |q.1 ⬝ᵥ d|) : volume (Gq x₀ d n t q) ≤ ENNReal.ofReal (t * Λ) := by
  set a := q.1 ⬝ᵥ d
  set b := q.1 ⬝ᵥ n
  set c := (q.2 - q.1 ⬝ᵥ x₀) / a
  have hsub : Gq x₀ d n t q ⊆ uIcc c (c - t * b / a) := by
    rintro u ⟨s, hs, he⟩
    rw [dot_pt] at he
    have hu : u = c - s * b / a := by
      simp only [c]; field_simp; linarith
    rw [hu]
    rcases le_total 0 (b / a) with hba | hba
    · rw [uIcc_of_ge (by nlinarith [hs.2, mul_le_mul_of_nonneg_left hs.2 hba,
        show t * b / a = t * (b / a) by ring])]
      constructor
      · have : s * b / a ≤ t * b / a := by
          rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_right hs.2 hba
        linarith
      · have : 0 ≤ s * b / a := by rw [mul_div_assoc]; exact mul_nonneg hs.1 hba
        linarith
    · rw [uIcc_of_le (by nlinarith [mul_le_mul_of_nonpos_left hs.2 hba,
        show t * b / a = t * (b / a) by ring])]
      constructor
      · have : s * b / a ≤ 0 := by rw [mul_div_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hs.1 hba
        linarith
      · have : t * b / a ≤ s * b / a := by
          rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonpos_right hs.2 hba
        linarith
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_interval]
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 < |a| := abs_pos.2 hd
  rw [show c - t * b / a - c = -(t * (b / a)) by ring, abs_neg, abs_mul, abs_of_nonneg ht, abs_div]
  apply mul_le_mul_of_nonneg_left _ ht
  rw [div_le_iff₀ ha]; exact hΛ

/-- The parameters whose whole segment of height `t` misses the obstacles. -/
def Free (x₀ d n : P) (ℓ t : ℝ) : Set ℝ :=
  {u ∈ Ioo 0 ℓ | ∀ s ∈ Icc 0 t, pt x₀ d n u s ∉ Occ O}

/-- The linear map `(u, s) ↦ u d + s n`. -/
def Lmap (d n : P) : P →ₗ[ℝ] P := Matrix.toLin' !![d 0, n 0; d 1, n 1]

theorem Lmap_apply (d n v : P) : Lmap d n v = v 0 • d + v 1 • n := by
  ext i
  fin_cases i <;> simp [Lmap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

omit [Fintype ι] in
theorem volume_free {x₀ d n : P} {ℓ t A : ℝ} (hA0 : 0 ≤ A) (ht : 0 < t) (hJ : 0 < |d 0 * n 1 - n 0 * d 1|)
    (hA : volume (Strip x₀ d n ℓ t \ Occ O) ≤ ENNReal.ofReal A) :
    volume (Free O x₀ d n ℓ t) ≤ ENNReal.ofReal (A / (|d 0 * n 1 - n 0 * d 1| * t)) := by
  set J := |d 0 * n 1 - n 0 * d 1|
  set F := Free O x₀ d n ℓ t
  set B : Set P := Set.pi univ ![F, Ioc 0 t]
  have hB : volume B = volume F * ENNReal.ofReal t := by
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ioc]
  have himg : volume ((Lmap d n) '' B) = ENNReal.ofReal J * volume B := by
    rw [MeasureTheory.Measure.addHaar_image_linearMap, Lmap, LinearMap.det_toLin',
      Matrix.det_fin_two_of]
  have hsub : (fun h => -x₀ + h) ⁻¹' ((Lmap d n) '' B) ⊆ Strip x₀ d n ℓ t \ Occ O := by
    rintro y ⟨v, hv, hvy⟩
    simp only [B, Set.mem_pi, mem_univ, forall_const] at hv
    have hv0 : v 0 ∈ F := by simpa using hv 0
    have hv1 : v 1 ∈ Ioc 0 t := by simpa using hv 1
    have hy : y = pt x₀ d n (v 0) (v 1) := by
      rw [Lmap_apply] at hvy
      simp only [pt]
      rw [add_assoc, hvy]; simp
    refine ⟨⟨v 0, ⟨hv0.1.1.le, hv0.1.2.le⟩, v 1, hv1, hy⟩, ?_⟩
    rw [hy]
    exact hv0.2 (v 1) ⟨hv1.1.le, hv1.2⟩
  have h1 := (measure_mono hsub).trans hA
  rw [measure_preimage_add, himg, hB] at h1
  have hFfin : volume F ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volume (Icc (0 : ℝ) ℓ)) (by simp) (measure_mono ?_)
    intro u hu; exact ⟨hu.1.1.le, hu.1.2.le⟩
  have key : J * ((volume F).toReal * t) ≤ A := by
    have h2 : ENNReal.ofReal (J * ((volume F).toReal * t)) ≤ ENNReal.ofReal A := by
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hFfin]
      exact h1
    exact (ENNReal.ofReal_le_ofReal_iff hA0).1 h2
  rw [← ENNReal.ofReal_toReal hFfin]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The strip estimate.** If the points just behind the edge are free of obstacles and the
uncovered part of the strip has area at most `A`, then the parameters at which the edge does not
face a parallel half-plane within height `t` have measure at most
`A / (|det (d, n)| t) + t Λ` per half-plane. -/
theorem strip {x₀ d n : P} {ℓ t A Λ : ℝ} (hA0 : 0 ≤ A) (ht : 0 < t) (hJ : 0 < |d 0 * n 1 - n 0 * d 1|)
    (hΛ : ∀ k, ∀ q ∈ O k, q.1 ⬝ᵥ d ≠ 0 → |q.1 ⬝ᵥ n| ≤ Λ * |q.1 ⬝ᵥ d|) (hΛ0 : 0 ≤ Λ)
    (hbehind : ∀ u ∈ Ioo 0 ℓ, ∃ s₀ > 0, ∀ s ∈ Ioo (-s₀) 0, pt x₀ d n u s ∉ Occ O)
    (hA : volume (Strip x₀ d n ℓ t \ Occ O) ≤ ENNReal.ofReal A) :
    volume {u ∈ Icc 0 ℓ | ¬ Faces O x₀ d n t u} ≤
      ENNReal.ofReal (A / (|d 0 * n 1 - n 0 * d 1| * t) +
        (∑ k, ((O k).length : ℝ)) * (t * Λ)) := by
  classical
  set G : Set ℝ := ⋃ k, ⋃ q ∈ (O k).toFinset.filter (fun q => q.1 ⬝ᵥ d ≠ 0), Gq x₀ d n t q
  have hsub : {u ∈ Icc 0 ℓ | ¬ Faces O x₀ d n t u} ⊆ ({0, ℓ} ∪ Free O x₀ d n ℓ t) ∪ G := by
    rintro u ⟨hu, hnf⟩
    by_cases h0 : u = 0
    · left; left; simp [h0]
    by_cases hℓ : u = ℓ
    · left; left; simp [hℓ]
    have hu' : u ∈ Ioo 0 ℓ := ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), lt_of_le_of_ne hu.2 hℓ⟩
    by_cases hfree : ∀ s ∈ Icc 0 t, pt x₀ d n u s ∉ Occ O
    · left; right; exact ⟨hu', hfree⟩
    push Not at hfree
    obtain ⟨s₀, hs₀, hb⟩ := hbehind u hu'
    obtain ⟨k, q, hq, hqn, s, hs, hin, htight⟩ := first_hit O hs₀ hb hfree
    right
    by_cases hqd : q.1 ⬝ᵥ d = 0
    · exact absurd ⟨k, q, hq, hqd, hqn, s, hs, hin, htight⟩ hnf
    refine mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨q, ?_, s, hs, htight⟩⟩
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨hq, hqd⟩
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  have hfin : volume ({0, ℓ} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  have hG : volume G ≤ ENNReal.ofReal ((∑ k, ((O k).length : ℝ)) * (t * Λ)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ q ∈ (O k).toFinset.filter (fun q => q.1 ⬝ᵥ d ≠ 0), volume (Gq x₀ d n t q)
        ≤ ∑ q ∈ (O k).toFinset.filter (fun q => q.1 ⬝ᵥ d ≠ 0), ENNReal.ofReal (t * Λ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Finset.mem_filter, List.mem_toFinset] at hq
          exact volume_Gq ht.le hq.2 (hΛ k q hq.1 hq.2)
      _ ≤ ∑ _q ∈ (O k).toFinset, ENNReal.ofReal (t * Λ) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ((O k).toFinset.card : ENNReal) * ENNReal.ofReal (t * Λ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (((O k).length : ℝ) * (t * Λ)) := by
          rw [ENNReal.ofReal_mul (p := ((O k).length : ℝ)) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          gcongr
          exact_mod_cast List.toFinset_card_le _
  calc volume ({0, ℓ} ∪ Free O x₀ d n ℓ t) + volume G
      ≤ ENNReal.ofReal (A / (|d 0 * n 1 - n 0 * d 1| * t)) +
          ENNReal.ofReal ((∑ k, ((O k).length : ℝ)) * (t * Λ)) := by
        gcongr
        refine (measure_union_le _ _).trans ?_
        rw [hfin, zero_add]
        exact volume_free O hA0 ht hJ hA
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end

end Hull.Per
