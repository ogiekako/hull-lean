import Per.RigBase

/-!
# Facing edges of shrunken pieces

The strip estimate (`Per.Strip.strip`) for an edge `[Q1, Q2]` of the template piece `S`, carried
to the shrunken placement. The obstacles are the other shrunken pieces and the three half-planes
outside the pocket (`facing`). A parameter that faces a parallel half-plane of the opposite facing
meets an edge point of another template piece (`faces_cases`).

When the template has a unique mate for the edge (`glue`), the translations of the two pieces
differ, up to the shrink, by at most `γ` along the edge and `t` across it.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal

noncomputable section

/-- Points just behind the relative interior of an edge of a convex set are interior. -/
theorem behind_interior {V : Set P} (hV : Convex ℝ V) {z x₀ d n : P} (hz : z ∈ interior V)
    (hx0 : x₀ ∈ V) (hx1 : x₀ + d ∈ V) (hdn : d ⬝ᵥ n = 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (hlt : n ⬝ᵥ z < n ⬝ᵥ x₀) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ∃ s₀ : ℝ, s₀ > 0 ∧ ∀ s : ℝ, s ∈ Ioo (-s₀) 0 → x₀ + u • d + s • n ∈ interior V := by
  have hdd := dot_self_pos hd
  have hnn := dot_self_pos hn
  set K := |d ⬝ᵥ (x₀ - z)| / (d ⬝ᵥ d) with hK
  have hK0 : 0 ≤ K := by positivity
  set m := min u (1 - u) with hm
  have hm0 : 0 < m := lt_min hu.1 (by linarith [hu.2])
  set g := n ⬝ᵥ x₀ - n ⬝ᵥ z with hg
  have hg0 : 0 < g := by linarith
  refine ⟨m / (K + 1) * g / (n ⬝ᵥ n), by positivity, fun s hs => ?_⟩
  set p := x₀ + u • d + s • n with hp
  set θ := -s * (n ⬝ᵥ n) / g with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]; apply div_pos _ hg0; nlinarith [hs.2]
  have hθm : θ < m / (K + 1) := by
    rw [hθ, div_lt_iff₀ hg0]
    have := hs.1
    rw [neg_lt] at this
    calc -s * (n ⬝ᵥ n) < m / (K + 1) * g / (n ⬝ᵥ n) * (n ⬝ᵥ n) := by
          exact mul_lt_mul_of_pos_right this hnn
      _ = m / (K + 1) * g := by field_simp
  have hmK : m / (K + 1) ≤ m := div_le_self hm0.le (by linarith)
  have hm1 : m ≤ 1 / 2 := by
    rw [hm]; rcases le_total u (1 - u) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hθ1 : θ < 1 := by linarith
  set x := (1 - θ)⁻¹ • (p - θ • z) with hx
  have h1θ : 0 < 1 - θ := by linarith
  -- `x` lies on the edge line
  have hnx : n ⬝ᵥ (x - x₀) = 0 := by
    rw [hx, dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, hp,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, dotProduct_comm n d, hdn]
    have : θ * g = -s * (n ⬝ᵥ n) := by rw [hθ]; field_simp
    field_simp
    linarith
  -- its parameter along the edge
  set u' := d ⬝ᵥ (x - x₀) / (d ⬝ᵥ d) with hu'
  have hxe : x = x₀ + u' • d := by
    have := decomp2 hdn hd hn (x - x₀)
    rw [hnx, zero_div, zero_smul, add_zero] at this
    rw [hu', ← this]; abel
  have hdx : d ⬝ᵥ (x - x₀) = (1 - θ)⁻¹ * (u * (d ⬝ᵥ d) + θ * (d ⬝ᵥ (x₀ - z))) := by
    rw [hx, dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul, hp,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hdn, dotProduct_sub]
    field_simp
    ring
  have hKb : |d ⬝ᵥ (x₀ - z)| = K * (d ⬝ᵥ d) := by rw [hK]; field_simp
  have hab := abs_le.1 (le_of_eq hKb)
  have hu'0 : 0 < u' := by
    rw [hu', hdx]
    apply div_pos _ hdd
    apply mul_pos (inv_pos.2 h1θ)
    have hθK : θ * K < u := by
      have : θ * (K + 1) < m := by rwa [lt_div_iff₀ (by linarith)] at hθm
      have := min_le_left u (1 - u)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hab.1 hθ0.le]
  have hu'1 : u' < 1 := by
    rw [hu', hdx, div_lt_one hdd, inv_mul_lt_iff₀ h1θ]
    have hθK : θ * (K + 1) < 1 - u := by
      have : θ * (K + 1) < m := by rwa [lt_div_iff₀ (by linarith)] at hθm
      have := min_le_right u (1 - u)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hab.2 hθ0.le]
  have hxV : x ∈ V := by
    rw [hxe]
    have := hV hx0 hx1 (a := 1 - u') (b := u') (by linarith) hu'0.le (by ring)
    convert this using 1
    simp only [smul_add, sub_smul, one_smul]
    abel
  have hpx : p = (1 - θ) • x + θ • z := by
    rw [hx, smul_smul, mul_inv_cancel₀ h1θ.ne', one_smul]; abel
  have hseg : p ∈ openSegment ℝ z x := ⟨θ, 1 - θ, hθ0, h1θ, by ring, by rw [hpx]; abel⟩
  exact hV.openSegment_interior_closure_subset_interior hz (subset_closure hxV) hseg

namespace Cfg

variable {π : PT} (C : Cfg π)

/-- The obstacles seen from the piece `S`: the other shrunken pieces and the exterior. -/
def obs (S : PPc π) : PPc π ⊕ Fin 3 → RRep
  | .inl j => if j = S then [((0 : P), -1)] else C.V j
  | .inr i => π.ext i

theorem hSet_obs_self (S : PPc π) : HSet (C.obs S (.inl S)) = ∅ := by
  ext y
  simp [obs, HSet]

variable {C} {r : ℝ}

theorem OK.interior_pocket (hC : C.OK r) {S : PPc π} {y : P} (hy : y ∈ interior (HSet (C.V S)))
    (i : Fin 3) : y ∉ HSet (π.ext i) := by
  have hy' : y ∈ interior (HSet π.pocket) := interior_mono (hC.inside S) hy
  have hne1 : (![-1, 0] : P) ≠ 0 := fun h => by simpa using congrFun h 0
  have hne2 : (![0, 1] : P) ≠ 0 := fun h => by simpa using congrFun h 1
  have hne3 : (![12, -5] : P) ≠ 0 := fun h => by simpa using congrFun h 0
  have a1 := lt_of_mem_interior hy' (q := (![-1, 0], 0)) (by simp [PT.pocket]) hne1
  have a2 := lt_of_mem_interior hy' (q := (![0, 1], π.N)) (by simp [PT.pocket]) hne2
  have a3 := lt_of_mem_interior hy' (q := (![12, -5], 12 * π.N)) (by simp [PT.pocket]) hne3
  simp only [dot_vec] at a1 a2 a3
  intro h
  fin_cases i <;>
  simp only [PT.ext, HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;> linarith

/-- **The strip estimate for an edge of a shrunken piece.** The edge is the image of the template
segment `[Q1, Q2]` on the row `qS`. -/
theorem facing (hC : C.OK r) {S : PPc π} {qS : P × ℝ} (hqS : qS ∈ π.L0 S)
    {Q1 Q2 : P} (hQ1 : Q1 ∈ HSet (π.L0 S)) (hQ2 : Q2 ∈ HSet (π.L0 S))
    (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hJ : 0 < |(Q2 - Q1) 0 * qS.1 1 - qS.1 0 * (Q2 - Q1) 1|)
    {t Λ A : ℝ} (ht : 0 < t) (hA0 : 0 ≤ A)
    (hA : volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤ ENNReal.ofReal A)
    (hΛ : ∀ j, ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 → |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)|)
    (hΛe : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 →
      |q.1 ⬝ᵥ qS.1| ≤ Λ * |q.1 ⬝ᵥ (Q2 - Q1)|)
    (hΛ0 : 0 ≤ Λ) :
    volume {u ∈ Icc (0 : ℝ) 1 |
        ¬ Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 t u} ≤
      ENNReal.ofReal (A / (|(C.mp S Q2 - C.mp S Q1) 0 * qS.1 1 -
          qS.1 0 * (C.mp S Q2 - C.mp S Q1) 1| * t) +
        (∑ k, ((C.obs S k).length : ℝ)) * (t * (Λ / (1 - C.s)))) := by
  have hs1 := hC.s1
  have h1s : 0 < 1 - C.s := by linarith
  set n := qS.1 with hn
  set x₀ := C.mp S Q1 with hx₀
  set d := C.mp S Q2 - C.mp S Q1 with hd
  have hdQ : d = (1 - C.s) • (Q2 - Q1) := C.mp_sub S Q1 Q2
  have hnne : n ≠ 0 := hC.nz S qS hqS
  have hdn0 : (Q2 - Q1) ⬝ᵥ n = 0 := by
    rw [dotProduct_comm, dotProduct_sub, hQ1e, hQ2e, sub_self]
  have hdn : d ⬝ᵥ n = 0 := by rw [hdQ, smul_dotProduct, hdn0, smul_zero]
  have hdne : d ≠ 0 := by
    intro h0
    rw [hdQ] at h0
    rcases smul_eq_zero.1 h0 with h | h
    · linarith
    · rw [h] at hJ; simp at hJ
  -- the level of the row of `qS` in the shrunken piece
  set qV : P × ℝ := (qS.1, (1 - C.s) * (qS.2 + qS.1 ⬝ᵥ C.t S) +
    C.s * (qS.1 ⬝ᵥ (C.c S + C.t S))) with hqV
  have hqVmem : qV ∈ C.V S := C.mem_V.2 ⟨qS, hqS, rfl⟩
  have hx₀lev : n ⬝ᵥ x₀ = qV.2 := by
    have := C.dot_mp (k := S) qS Q1
    rw [hQ1e, sub_self, mul_zero, sub_eq_zero] at this
    exact this
  refine strip (C.obs S) hA0 ht ?_ ?_ (div_nonneg hΛ0 h1s.le) ?_ ?_
  · rw [hdQ]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (1 - C.s) * (Q2 - Q1) 0 * n 1 - n 0 * ((1 - C.s) * (Q2 - Q1) 1) =
      (1 - C.s) * ((Q2 - Q1) 0 * n 1 - n 0 * (Q2 - Q1) 1) by ring, abs_mul, abs_of_pos h1s]
    exact mul_pos h1s hJ
  · intro k q hq hqd
    have hqd' : q.1 ⬝ᵥ (Q2 - Q1) ≠ 0 := by
      intro h0; apply hqd; rw [hdQ, dotProduct_smul, h0, smul_zero]
    have hdq : |q.1 ⬝ᵥ d| = (1 - C.s) * |q.1 ⬝ᵥ (Q2 - Q1)| := by
      rw [hdQ, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos h1s]
    rw [hdq, show Λ / (1 - C.s) * ((1 - C.s) * |q.1 ⬝ᵥ (Q2 - Q1)|) =
      Λ * |q.1 ⬝ᵥ (Q2 - Q1)| by field_simp]
    rcases k with j | i
    · by_cases hj : j = S
      · simp only [obs, hj, if_true, List.mem_singleton] at hq
        rw [hq] at hqd; simp at hqd
      · simp only [obs, hj, if_false] at hq
        obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
        simpa using hΛ j q₀ hq₀ (by simpa using hqd')
    · exact hΛe i q hq hqd'
  · intro u hu
    have hz := hC.center_mem_interior S
    have hlt : n ⬝ᵥ C.mp S (C.c S) < n ⬝ᵥ x₀ := by
      rw [hx₀lev]; exact lt_of_mem_interior hz hqVmem hnne
    obtain ⟨s₀, hs₀, hb⟩ := behind_interior (convex_hSet (C.V S)) hz
      (C.mp_mem hs1 hQ1) (by rw [hd, add_sub_cancel]; exact C.mp_mem hs1 hQ2) hdn hdne hnne hlt hu
    refine ⟨s₀, hs₀, fun s hs hocc => ?_⟩
    have hin := hb s hs
    obtain ⟨k, hk⟩ := mem_iUnion.1 hocc
    rcases k with j | i
    · by_cases hj : j = S
      · rw [hj, hSet_obs_self] at hk; exact hk
      · simp only [obs, hj, if_false] at hk
        exact hC.not_mem_of_interior hj hin hk
    · exact hC.interior_pocket hin i hk
  · refine le_trans (measure_mono ?_) hA
    rintro y ⟨⟨u, hu, s, hs, rfl⟩, hocc⟩
    have hnot : ∀ k, pt x₀ d n u s ∉ HSet (C.obs S k) := fun k h =>
      hocc (mem_iUnion.2 ⟨k, h⟩)
    refine ⟨?_, ?_⟩
    · by_contra hp
      obtain ⟨i, hi⟩ := PT.mem_ext_or hp
      exact hnot (.inr i) hi
    · rw [mem_iUnion]
      rintro ⟨j, hj⟩
      by_cases hjS : j = S
      · rw [hjS] at hj
        have := hj qV hqVmem
        rw [dot_pt, hx₀lev, dotProduct_comm n d, hdn, mul_zero, add_zero] at this
        have := dot_self_pos hnne
        nlinarith [hs.1]
      · exact hnot (.inl j) (by simpa only [obs, hjS, if_false] using hj)

/-- What a facing parameter meets: an edge point of another template piece, or an exterior
half-plane. -/
theorem faces_cases (hs1 : C.s < 1) {S : PPc π} {x₀ d n : P} {t u : ℝ}
    (hf : Faces (C.obs S) x₀ d n t u) :
    (∃ j, j ≠ S ∧ ∃ q ∈ π.L0 j, q.1 ⬝ᵥ d = 0 ∧ q.1 ⬝ᵥ n < 0 ∧ ∃ s ∈ Icc 0 t,
        ∃ x ∈ HSet (π.L0 j), q.1 ⬝ᵥ x = q.2 ∧ pt x₀ d n u s = C.mp j x) ∨
      (∃ i, ∃ q ∈ π.ext i, q.1 ⬝ᵥ d = 0 ∧ q.1 ⬝ᵥ n < 0) := by
  obtain ⟨k, q, hq, hqd, hqn, s, hs, hin, htight⟩ := hf
  rcases k with j | i
  · by_cases hj : j = S
    · simp only [obs, hj, if_true, List.mem_singleton] at hq
      rw [hq] at hqn; simp at hqn
    · simp only [obs, hj, if_false] at hq hin
      obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
      rw [C.hSet_V hs1] at hin
      obtain ⟨x, hx, hpx⟩ := hin
      have e := C.dot_mp (k := j) q₀ x
      rw [← hpx] at htight
      simp only at htight hqd hqn
      rw [htight, sub_self] at e
      have h1s : (1 - C.s) ≠ 0 := by linarith
      have : q₀.1 ⬝ᵥ x = q₀.2 := by
        have := mul_eq_zero.1 e.symm
        rcases this with h | h
        · exact absurd h h1s
        · linarith
      exact Or.inl ⟨j, hj, q₀, hq₀, hqd, hqn, s, hs, x, hx, this, hpx.symm⟩
  · exact Or.inr ⟨i, q, hq, hqd, hqn⟩

/-! ## Unique mates -/

/-- If the parameters of `[0, 1]` that do not satisfy `F` have measure at most `γ < 1`, and those
satisfying `F` lie in `[α, α + 1]`, then `|α| ≤ γ`. -/
theorem abs_le_of_window {F : ℝ → Prop} {γ α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB : volume {u ∈ Icc (0 : ℝ) 1 | ¬ F u} ≤ ENNReal.ofReal γ)
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, F u → α ≤ u ∧ u ≤ α + 1) : |α| ≤ γ := by
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    set m := min (-α) 1
    have hsub : Ioc (1 - m) 1 ⊆ {u ∈ Icc (0 : ℝ) 1 | ¬ F u} := by
      intro u hu
      have hm1 : m ≤ 1 := min_le_right _ _
      have hm2 : m ≤ -α := min_le_left _ _
      refine ⟨⟨by linarith [hu.1], hu.2⟩, fun hf => ?_⟩
      have := (hF u ⟨by linarith [hu.1], hu.2⟩ hf).2
      linarith [hu.1]
    have := (measure_mono hsub).trans hB
    rw [Real.volume_Ioc, show 1 - (1 - m) = m by ring,
      ENNReal.ofReal_le_ofReal_iff hγ0] at this
    · rcases min_cases (-α) 1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [show m = min (-α) 1 from rfl, h1] at this <;>
        linarith
  · by_contra h
    push Not at h
    set m := min α 1
    have hsub : Ico 0 m ⊆ {u ∈ Icc (0 : ℝ) 1 | ¬ F u} := by
      intro u hu
      have hm1 : m ≤ 1 := min_le_right _ _
      have hm2 : m ≤ α := min_le_left _ _
      refine ⟨⟨hu.1, by linarith [hu.2]⟩, fun hf => ?_⟩
      have := (hF u ⟨hu.1, by linarith [hu.2]⟩ hf).1
      linarith [hu.2]
    have := (measure_mono hsub).trans hB
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff hγ0] at this
    rcases min_cases α 1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [show m = min α 1 from rfl, h1] at this <;>
      linarith

/-- Some parameter satisfies `F` if the others have measure less than one. -/
theorem exists_of_window {F : ℝ → Prop} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB : volume {u ∈ Icc (0 : ℝ) 1 | ¬ F u} ≤ ENNReal.ofReal γ) : ∃ u ∈ Icc (0 : ℝ) 1, F u := by
  by_contra h
  push Not at h
  have hsub : Icc (0 : ℝ) 1 ⊆ {u ∈ Icc (0 : ℝ) 1 | ¬ F u} := fun u hu => ⟨hu, h u hu⟩
  have := (measure_mono hsub).trans hB
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff hγ0] at this
  linarith

/-- **A unique mate.** The edge `[Q1, Q2]` of `S` on the row `qS` faces, among all template rows,
only the row `qM` of `M`, whose edge lies on the same line within `[Q1, Q2]`. Then the relative
translation `D` is within `γ` along the edge and `t` across it. -/
theorem glue (hC : C.OK r) {S M : PPc π} {qS qM : P × ℝ} {Q1 Q2 : P} (hqS : qS ∈ π.L0 S)
    (hQ : Q1 ≠ Q2) (hQ1e : qS.1 ⬝ᵥ Q1 = qS.2) (hQ2e : qS.1 ⬝ᵥ Q2 = qS.2)
    (hMline : ∀ x ∈ HSet (π.L0 M), qM.1 ⬝ᵥ x = qM.2 →
      qS.1 ⬝ᵥ x = qS.2 ∧ (Q2 - Q1) ⬝ᵥ Q1 ≤ (Q2 - Q1) ⬝ᵥ x ∧ (Q2 - Q1) ⬝ᵥ x ≤ (Q2 - Q1) ⬝ᵥ Q2)
    (huniq : ∀ j, j ≠ S → ∀ q ∈ π.L0 j, q.1 ⬝ᵥ (Q2 - Q1) = 0 → q.1 ⬝ᵥ qS.1 < 0 →
      j = M ∧ q = qM)
    (hext : ∀ i, ∀ q ∈ π.ext i, q.1 ⬝ᵥ (Q2 - Q1) = 0 → ¬ q.1 ⬝ᵥ qS.1 < 0)
    {t γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hγ : volume {u ∈ Icc (0 : ℝ) 1 |
        ¬ Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) qS.1 t u} ≤ ENNReal.ofReal γ) :
    |(Q2 - Q1) ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S))| ≤
        γ * ((1 - C.s) * ((Q2 - Q1) ⬝ᵥ (Q2 - Q1))) ∧
      0 ≤ qS.1 ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S)) ∧
      qS.1 ⬝ᵥ (C.t M - C.t S + C.s • (C.c M - C.c S)) ≤ t * (qS.1 ⬝ᵥ qS.1) := by
  have hs1 := hC.s1
  have h1s : 0 < 1 - C.s := by linarith
  set d0 := Q2 - Q1 with hd0
  set n := qS.1 with hn
  set D := C.t M - C.t S + C.s • (C.c M - C.c S) with hD
  have hdQ : C.mp S Q2 - C.mp S Q1 = (1 - C.s) • d0 := C.mp_sub S Q1 Q2
  have hdn0 : d0 ⬝ᵥ n = 0 := by
    rw [hd0, dotProduct_comm, dotProduct_sub, hQ1e, hQ2e, sub_self]
  have hnn : 0 < n ⬝ᵥ n := dot_self_pos (hC.nz S qS hqS)
  have hdd : 0 < d0 ⬝ᵥ d0 := dot_self_pos (sub_ne_zero.2 hQ.symm)
  · -- what a facing parameter gives
    have key : ∀ u ∈ Icc (0 : ℝ) 1,
        Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) n t u →
        (0 ≤ u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D ∧
          u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D ≤ (1 - C.s) * (d0 ⬝ᵥ d0)) ∧
        (0 ≤ n ⬝ᵥ D ∧ n ⬝ᵥ D ≤ t * (n ⬝ᵥ n)) := by
      intro u _ hf
      rcases C.faces_cases hs1 hf with ⟨j, hj, q, hq, hqd, hqn, s', hs', x, hx, hxq, hpx⟩ |
        ⟨i, q, hq, hqd, hqn⟩
      · have hqd0 : q.1 ⬝ᵥ d0 = 0 := by
          rw [hdQ, dotProduct_smul, smul_eq_mul] at hqd
          rcases mul_eq_zero.1 hqd with h | h
          · linarith
          · exact h
        obtain ⟨rfl, rfl⟩ := huniq j hj q hq hqd0 hqn
        obtain ⟨hxl, hx1, hx2⟩ := hMline x hx hxq
        rw [hdQ] at hpx
        have e1 := congrArg (fun y => d0 ⬝ᵥ y) hpx
        have e2 := congrArg (fun y => n ⬝ᵥ y) hpx
        simp only [pt, Cfg.mp, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
          hdn0] at e1
        simp only [pt, Cfg.mp, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul] at e2
        rw [dotProduct_comm n d0, hdn0] at e2
        have hdQ1 : d0 ⬝ᵥ Q2 - d0 ⬝ᵥ Q1 = d0 ⬝ᵥ d0 := by
          rw [← dotProduct_sub, hd0]
        have E1 : u * ((1 - C.s) * (d0 ⬝ᵥ d0)) - d0 ⬝ᵥ D = (1 - C.s) * (d0 ⬝ᵥ x - d0 ⬝ᵥ Q1) := by
          simp only [hD, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
          linarith
        have E2 : n ⬝ᵥ D = s' * (n ⬝ᵥ n) := by
          have hxl' : n ⬝ᵥ x = n ⬝ᵥ Q1 := by rw [hQ1e]; exact hxl
          have hxl'' : C.s * (n ⬝ᵥ x) = C.s * (n ⬝ᵥ Q1) := by rw [hxl']
          simp only [hD, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
          linarith
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [E1]; exact mul_nonneg h1s.le (by linarith)
        · rw [E1]; exact mul_le_mul_of_nonneg_left (by linarith) h1s.le
        · rw [E2]; exact mul_nonneg hs'.1 hnn.le
        · rw [E2]; exact mul_le_mul_of_nonneg_right hs'.2 hnn.le
      · exact absurd hqn (hext i q hq (by
          rw [hdQ, dotProduct_smul, smul_eq_mul] at hqd
          rcases mul_eq_zero.1 hqd with h | h
          · linarith
          · exact h))
    have hk : 0 < (1 - C.s) * (d0 ⬝ᵥ d0) := mul_pos h1s hdd
    set α := d0 ⬝ᵥ D / ((1 - C.s) * (d0 ⬝ᵥ d0)) with hα
    have hwin : ∀ u ∈ Icc (0 : ℝ) 1,
        Faces (C.obs S) (C.mp S Q1) (C.mp S Q2 - C.mp S Q1) n t u → α ≤ u ∧ u ≤ α + 1 := by
      intro u hu hf
      obtain ⟨⟨h1, h2⟩, -⟩ := key u hu hf
      refine ⟨?_, ?_⟩
      · rw [hα, div_le_iff₀ hk]; linarith
      · rw [hα, div_add_one hk.ne', le_div_iff₀ hk]; linarith
    have habs := abs_le_of_window hγ0 hγ1 hγ hwin
    obtain ⟨u, hu, hf⟩ := exists_of_window hγ0 hγ1 hγ
    obtain ⟨-, hn1, hn2⟩ := key u hu hf
    refine ⟨?_, hn1, hn2⟩
    have : d0 ⬝ᵥ D = α * ((1 - C.s) * (d0 ⬝ᵥ d0)) := by rw [hα]; field_simp
    rw [this, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_right habs hk.le

end Cfg

end

end Hull.Per
