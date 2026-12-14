import Per.PTCover
import Per.Mult
import Per.Shrink
import Per.Strip

/-!
# Shrunken placements of the upper pocket template

Part (II) of `lem:perlock` in `PERIM-PLAN.md`. Each template piece `k` is translated by `t k` and
shrunk by the factor `1 - s` about `c k + t k` (`c k` an inner point of the template piece). The
hypotheses are only that the shrunken pieces lie in the pocket and have disjoint interiors.

* `uncov_le`: the uncovered area of the pocket is at most `2 s` times its area, by the covering of
  the pocket by the template (`PT.CoverOK.cover`).
* `facing`: the strip estimate (`Per.Strip.strip`) for an edge of a shrunken piece, with the other
  shrunken pieces and the exterior of the pocket as obstacles.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal

noncomputable section

/-- The three half-planes outside the pocket. -/
def PT.ext (π : PT) : Fin 3 → RRep :=
  ![[(![1, 0], 0)], [(![0, -1], -π.N)], [(![-12, 5], -12 * π.N)]]

theorem PT.mem_ext_or {π : PT} {y : P} (hy : y ∉ HSet π.pocket) : ∃ i, y ∈ HSet (π.ext i) := by
  rw [PT.mem_pocket] at hy
  by_contra hne
  push Not at hne
  apply hy
  have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
  simp only [PT.ext, HSet, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec, not_le, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A point of the interior of a half-plane set is strictly inside each row with a nonzero
normal. -/
theorem lt_of_mem_interior {L : RRep} {y : P} (hy : y ∈ interior (HSet L)) {q : P × ℝ} (hq : q ∈ L)
    (hn : q.1 ≠ 0) : q.1 ⬝ᵥ y < q.2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hpos : 0 < q.1 ⬝ᵥ q.1 := dot_self_pos hn
  set δ := ε / (2 * (‖q.1‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hmem : y + δ • q.1 ∈ HSet L := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ0, hδ]
    have h1 : 0 ≤ ‖q.1‖ := norm_nonneg _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hmem q hq
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-- Points where every row with a nonzero normal is strict are interior. -/
theorem mem_interior_of_lt {L : RRep} {y : P} (h0 : ∀ q ∈ L, q.1 = 0 → 0 ≤ q.2)
    (h : ∀ q ∈ L, q.1 ≠ 0 → q.1 ⬝ᵥ y < q.2) : y ∈ interior (HSet L) := by
  set U := {z : P | ∀ q ∈ L, q.1 ≠ 0 → q.1 ⬝ᵥ z < q.2}
  have hU : IsOpen U := by
    have e : U = ⋂ q ∈ {q | q ∈ L}, {z : P | q.1 ≠ 0 → q.1 ⬝ᵥ z < q.2} := by
      ext z; simp [U]
    rw [e]
    refine (List.finite_toSet L).isOpen_biInter fun q _ => ?_
    by_cases hq : q.1 ≠ 0
    · simp only [hq, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt (by fun_prop) continuous_const
    · simp only [hq, IsEmpty.forall_iff, setOf_true, isOpen_univ]
  have hsub : U ⊆ HSet L := by
    intro z hz q hq
    by_cases hn : q.1 = 0
    · rw [hn, zero_dotProduct]; exact h0 q hq hn
    · exact (hz q hq hn).le
  refine interior_maximal hsub hU ?_
  intro q hq hn
  exact h q (by simpa using hq) hn

/-- In the plane, a vector splits along two orthogonal nonzero vectors. -/
theorem decomp2 {d n : P} (hdn : d ⬝ᵥ n = 0) (hd : d ≠ 0) (hn : n ≠ 0) (v : P) :
    v = (d ⬝ᵥ v / (d ⬝ᵥ d)) • d + (n ⬝ᵥ v / (n ⬝ᵥ n)) • n := by
  have hdd := dot_self_pos hd
  have hnn := dot_self_pos hn
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ hdd.ne' hnn.ne',
    eq_div_iff (by positivity)]
  simp only [dot_two] at hdn hdd hnn ⊢
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linear_combination (v 0 * (d 1 * n 1 - d 0 * n 0) - v 1 * (d 1 * n 0 + d 0 * n 1)) * hdn
  · simp only [Fin.mk_one, Fin.isValue]
    linear_combination (v 1 * (d 0 * n 0 - d 1 * n 1) - v 0 * (d 0 * n 1 + d 1 * n 0)) * hdn

theorem wt_pos {n : P} (hn : n ≠ 0) : 0 < wt n := by
  unfold wt
  by_contra hle
  push Not at hle
  have h0 : n 0 = 0 := abs_eq_zero.1
    (le_antisymm (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)]) (abs_nonneg _))
  have h1 : n 1 = 0 := abs_eq_zero.1
    (le_antisymm (by linarith [abs_nonneg (n 0), abs_nonneg (n 1)]) (abs_nonneg _))
  exact hn (by ext i; fin_cases i <;> simp [h0, h1])

/-! ## Placements -/

/-- Translations, inner centers and the shrink factor. -/
structure Cfg (π : PT) where
  t : PPc π → P
  c : PPc π → P
  s : ℝ

namespace Cfg

variable {π : PT} (C : Cfg π)

/-- The shrunken placed piece. -/
def V (k : PPc π) : RRep := ((π.L0 k).shift (C.t k)).shrink (C.c k + C.t k) C.s

/-- The point map of the piece `k`. -/
def mp (k : PPc π) (x : P) : P := x + C.t k + C.s • (C.c k - x)

theorem mp_eq (k : PPc π) (x : P) :
    C.mp k x = C.c k + C.t k + (1 - C.s) • (x + C.t k - (C.c k + C.t k)) := by
  simp only [mp, sub_smul, one_smul, smul_sub, smul_add]
  abel

theorem mp_sub (k : PPc π) (x y : P) : C.mp k y - C.mp k x = (1 - C.s) • (y - x) := by
  simp only [mp, sub_smul, one_smul, smul_sub]
  abel

theorem hSet_V {k : PPc π} (hs : C.s < 1) : HSet (C.V k) = C.mp k '' HSet (π.L0 k) := by
  rw [V, hSet_shrink hs, hSet_shift]
  ext y
  simp only [mem_image, Shift, mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - C.t k, hx, ?_⟩
    rw [mp_eq, sub_add_cancel]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x + C.t k, by simpa using hx, ?_⟩
    rw [mp_eq]

theorem mp_mem {k : PPc π} (hs : C.s < 1) {x : P} (hx : x ∈ HSet (π.L0 k)) :
    C.mp k x ∈ HSet (C.V k) := by
  rw [C.hSet_V hs]; exact mem_image_of_mem _ hx

/-- A row of the shrunken piece and the corresponding template row. -/
theorem mem_V {k : PPc π} {q' : P × ℝ} : q' ∈ C.V k ↔ ∃ q ∈ π.L0 k,
    q' = (q.1, (1 - C.s) * (q.2 + q.1 ⬝ᵥ C.t k) + C.s * (q.1 ⬝ᵥ (C.c k + C.t k))) := by
  simp only [V, mem_shrink, mem_shift_iff]
  constructor
  · rintro ⟨q₁, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩

/-- Tightness transfers along the point map. -/
theorem dot_mp {k : PPc π} (q : P × ℝ) (x : P) :
    q.1 ⬝ᵥ C.mp k x - ((1 - C.s) * (q.2 + q.1 ⬝ᵥ C.t k) + C.s * (q.1 ⬝ᵥ (C.c k + C.t k))) =
      (1 - C.s) * (q.1 ⬝ᵥ x - q.2) := by
  simp only [mp, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  ring

theorem measurableSet_V (k : PPc π) : MeasurableSet (HSet (C.V k)) :=
  (isClosed_hSet _).measurableSet

theorem volume_V {k : PPc π} (hs : C.s < 1) :
    volume (HSet (C.V k)) = ENNReal.ofReal ((1 - C.s) ^ 2) * volume (HSet (π.L0 k)) := by
  rw [C.hSet_V hs]
  have e : C.mp k = (fun y => y + C.t k) ∘ (AffineMap.homothety (C.c k) (1 - C.s) : P → P) := by
    funext x
    simp only [Function.comp, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, mp,
      smul_sub, sub_smul, one_smul]
    abel
  rw [e, image_comp, image_add_right, measure_preimage_add_right, volume_homothety]

/-! ## The hypotheses -/

/-- The shrunken pieces lie in the pocket and have disjoint interiors. The template rows have
nonzero normals and margin `r` at the inner centers. -/
structure OK (r : ℝ) : Prop where
  s0 : 0 ≤ C.s
  s1 : C.s < 1
  r0 : 0 < r
  inside : ∀ k, HSet (C.V k) ⊆ HSet π.pocket
  disj : Disj C.V
  nz : ∀ k, ∀ q ∈ π.L0 k, q.1 ≠ 0
  margin : ∀ k, Margin (π.L0 k) (C.c k) r

variable {C} {r : ℝ}

theorem OK.center_mem_interior (hC : C.OK r) (k : PPc π) :
    C.mp k (C.c k) ∈ interior (HSet (C.V k)) := by
  refine mem_interior_of_lt (fun q hq h0 => ?_) (fun q hq hn => ?_)
  · obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
    exact absurd h0 (hC.nz k q₀ hq₀)
  · obtain ⟨q₀, hq₀, rfl⟩ := C.mem_V.1 hq
    have h1 := C.dot_mp (k := k) q₀ (C.c k)
    have h2 := hC.margin k q₀ hq₀
    have hw : 0 < wt q₀.1 := wt_pos (hC.nz k q₀ hq₀)
    have h3 : 0 < 1 - C.s := by linarith [hC.s1]
    have hrw := mul_pos hC.r0 hw
    have h4 : q₀.1 ⬝ᵥ C.c k - q₀.2 < 0 := by linarith
    have h5 := mul_neg_of_pos_of_neg h3 h4
    simp only at h1 ⊢
    linarith

theorem OK.interior_nonempty (hC : C.OK r) (k : PPc π) : (interior (HSet (C.V k))).Nonempty :=
  ⟨_, hC.center_mem_interior k⟩

/-- A point of the interior of one piece lies in no other piece. -/
theorem OK.not_mem_of_interior (hC : C.OK r) {k j : PPc π} (hkj : j ≠ k) {y : P}
    (hy : y ∈ interior (HSet (C.V k))) : y ∉ HSet (C.V j) := by
  intro hyj
  have hcl : y ∈ closure (interior (HSet (C.V j))) := by
    rw [(convex_hSet _).closure_interior_eq_closure_of_nonempty_interior
      (hC.interior_nonempty j)]
    exact subset_closure hyj
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ isOpen_interior hy
  exact Set.disjoint_left.1 (hC.disj j k hkj) hz2 hz1

/-! ## The uncovered area -/

theorem volume_union_ge (hC : C.OK r) :
    ∑ k, volume (HSet (C.V k)) ≤ volume (⋃ k, HSet (C.V k)) := by
  classical
  simp only [volume_hSet_eq_interior]
  have e := measure_iUnion (μ := volume) (fun i j hij => hC.disj i j hij)
    (fun k => (isOpen_interior (s := HSet (C.V k))).measurableSet)
  rw [tsum_fintype] at e
  rw [← e]
  exact measure_mono (iUnion_mono fun k => interior_subset)

theorem volume_pocket_le_sum (h : ∃ β, π.CoverOK β) :
    volume (HSet π.pocket) ≤ ∑ k, volume (HSet (π.L0 k)) := by
  obtain ⟨β, hβ⟩ := h
  refine (measure_mono fun y hy => ?_).trans (measure_iUnion_fintype_le _ _)
  obtain ⟨k, hk⟩ := hβ.cover hy
  exact mem_iUnion.2 ⟨k, hk⟩

theorem _root_.Hull.Per.PT.pocket_sub_ball (π : PT) (hN : 0 ≤ π.N) :
    HSet π.pocket ⊆ Metric.closedBall (0 : P) (3 * π.N) := by
  intro y hy
  rw [PT.mem_pocket] at hy
  obtain ⟨h0, h1, h2⟩ := hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

theorem _root_.Hull.Per.PT.volume_pocket_lt (π : PT) (hN : 0 ≤ π.N) : volume (HSet π.pocket) < ⊤ :=
  (measure_mono (π.pocket_sub_ball hN)).trans_lt measure_closedBall_lt_top

/-- **The uncovered area.** -/
theorem uncov_le (hC : C.OK r) (hcov : ∃ β, π.CoverOK β) (hN : 0 ≤ π.N) :
    volume (HSet π.pocket \ ⋃ k, HSet (C.V k)) ≤
      ENNReal.ofReal (2 * C.s) * volume (HSet π.pocket) := by
  have hs1 := hC.s1
  have hs0 := hC.s0
  have hfin := π.volume_pocket_lt hN
  have hU : (⋃ k, HSet (C.V k)) ⊆ HSet π.pocket := iUnion_subset hC.inside
  have hUm : MeasurableSet (⋃ k, HSet (C.V k)) := MeasurableSet.iUnion C.measurableSet_V
  have hge : ENNReal.ofReal ((1 - C.s) ^ 2) * volume (HSet π.pocket) ≤
      volume (⋃ k, HSet (C.V k)) := by
    refine le_trans ?_ (volume_union_ge hC)
    simp_rw [C.volume_V hs1]
    rw [← Finset.mul_sum]
    gcongr
    exact volume_pocket_le_sum hcov
  rw [measure_sdiff hU hUm.nullMeasurableSet (ne_top_of_le_ne_top hfin.ne (measure_mono hU))]
  calc volume (HSet π.pocket) - volume (⋃ k, HSet (C.V k))
      ≤ volume (HSet π.pocket) - ENNReal.ofReal ((1 - C.s) ^ 2) * volume (HSet π.pocket) :=
        tsub_le_tsub_left hge _
    _ = ENNReal.ofReal (1 - (1 - C.s) ^ 2) * volume (HSet π.pocket) := by
        rw [ENNReal.ofReal_sub _ (sq_nonneg _), ENNReal.ofReal_one, ENNReal.sub_mul
          (fun _ _ => hfin.ne), one_mul]
    _ ≤ _ := by
        gcongr
        nlinarith

end Cfg

end

end Hull.Per
