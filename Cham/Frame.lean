import Cham.Glue

/-!
# The frame of the zero tiling

The first paragraph of the proof of the uniqueness lemma (`lem:uniquegrid`). The frame consists
of a base `[-7, W+7] × [-T, 0]` extended below by a triangle with slopes `±1/5`, and two walls on
it whose tops have slopes `±1/7`. Together with the grid `[0, W] × [0, H]` they form the convex
polygon `B₀`. If other pieces fill a convex region together with the frame, with the base fixed,
then the region is `B₀` and the walls do not move.

The proof follows the manuscript. The two base slopes and the two wall slopes have no opposite
edges among the pieces, so they are exposed. The region cannot extend beyond a vertical side of
the base, since that side would have to be covered by vertical edges of total length less than `T`.
Horizontal cancellation gives a top chord of length at least `W`, which together with the exposed
wall slopes uses the whole width. Finally the area fixes the height.
-/

namespace Hull.Cham

open Set Matrix Filter Topology MeasureTheory

noncomputable section

/-- The base: `[-7, W+7] × [-T, 0]` with a triangle below of slopes `±1/5`. -/
def baseRep (W T : ℝ) : RRep :=
  [(![-1, 0], 7), (![1, 0], W + 7), (![0, 1], 0), (![-1, -5], 5 * T + 7),
    (![1, -5], 5 * T + W + 7)]

/-- The left wall with vertices `(-7,0), (0,0), (0,H), (-7,H-1)`. -/
def wallLRep (H : ℝ) : RRep :=
  [(![-1, 0], 7), (![1, 0], 0), (![0, -1], 0), (![-1, 7], 7 * H)]

/-- The right wall, the reflection of the left one in `x = W/2`. -/
def wallRRep (W H : ℝ) : RRep :=
  [(![1, 0], W + 7), (![-1, 0], -W), (![0, -1], 0), (![1, 7], 7 * H + W)]

/-- The polygon `B₀`. -/
def B0Rep (W H T : ℝ) : RRep :=
  [(![-1, 0], 7), (![1, 0], W + 7), (![0, 1], H), (![-1, 7], 7 * H), (![1, 7], 7 * H + W),
    (![-1, -5], 5 * T + 7), (![1, -5], 5 * T + W + 7)]

theorem mem_base {W T : ℝ} {y : P} : y ∈ HSet (baseRep W T) ↔
    -7 ≤ y 0 ∧ y 0 ≤ W + 7 ∧ y 1 ≤ 0 ∧ -y 0 - 5 * y 1 ≤ 5 * T + 7 ∧
      y 0 - 5 * y 1 ≤ 5 * T + W + 7 := by
  simp only [HSet, baseRep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, mem_setOf_eq, dot_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2]

theorem mem_wallL {H : ℝ} {y : P} : y ∈ HSet (wallLRep H) ↔
    -7 ≤ y 0 ∧ y 0 ≤ 0 ∧ 0 ≤ y 1 ∧ -y 0 + 7 * y 1 ≤ 7 * H := by
  simp only [HSet, wallLRep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, mem_setOf_eq, dot_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1,
    h.2.2.2]

theorem mem_wallR {W H : ℝ} {y : P} : y ∈ HSet (wallRRep W H) ↔
    y 0 ≤ W + 7 ∧ W ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 7 * y 1 ≤ 7 * H + W := by
  simp only [HSet, wallRRep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, mem_setOf_eq, dot_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1,
    h.2.2.2]

theorem mem_B0 {W H T : ℝ} {y : P} : y ∈ HSet (B0Rep W H T) ↔
    -7 ≤ y 0 ∧ y 0 ≤ W + 7 ∧ y 1 ≤ H ∧ -y 0 + 7 * y 1 ≤ 7 * H ∧ y 0 + 7 * y 1 ≤ 7 * H + W ∧
      -y 0 - 5 * y 1 ≤ 5 * T + 7 ∧ y 0 - 5 * y 1 ≤ 5 * T + W + 7 := by
  simp only [HSet, B0Rep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, mem_setOf_eq, dot_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]

theorem v0 (a b : ℝ) : (![a, b] : P) 0 = a := rfl

theorem v1 (a b : ℝ) : (![a, b] : P) 1 = b := rfl

theorem dot_vec (a b : ℝ) (y : P) : (![a, b] : P) ⬝ᵥ y = a * y 0 + b * y 1 := by
  rw [dot_two]; simp

/-! ## Placed pieces -/

/-- The pieces `L0` translated by `t`. -/
def place {ι : Type*} (L0 : ι → RRep) (t : ι → P) : ι → RRep := fun k => (L0 k).shift (t k)

section Placed

variable {ι : Type*} {L0 : ι → RRep} {t : ι → P}

theorem mem_place {k : ι} {y : P} : y ∈ HSet (place L0 t k) ↔ y - t k ∈ HSet (L0 k) := by
  rw [place, hSet_shift]; rfl

theorem add_mem_place {k : ι} {y : P} (hy : y ∈ HSet (L0 k)) : y + t k ∈ HSet (place L0 t k) := by
  rw [mem_place, add_sub_cancel_right]; exact hy

theorem interior_place (k : ι) :
    interior (HSet (place L0 t k)) = Shift (interior (HSet (L0 k))) (t k) := by
  rw [place, hSet_shift, shift_eq, shift_eq]
  exact ((Homeomorph.addRight (-t k)).preimage_interior _).symm

theorem mem_interior_place {k : ι} {y : P} :
    y ∈ interior (HSet (place L0 t k)) ↔ y - t k ∈ interior (HSet (L0 k)) := by
  rw [interior_place]; rfl

theorem onFacet_place {a : ι} {x n : P} (h : OnFacet L0 a x n) :
    OnFacet (place L0 t) a (x + t a) n := by
  obtain ⟨hn, hside, δ, hδ, hD⟩ := h
  have e : ∀ y : P, y - t a - x = y - (x + t a) := fun y => by abel
  refine ⟨hn, fun y hy => ?_, ⟨δ, hδ, fun y hy hny => ?_⟩⟩
  · have := hside _ (mem_place.1 hy)
    rwa [e] at this
  · rw [mem_place]
    exact hD _ (by rwa [e]) (by rwa [e])

theorem no_mate_place {a : ι} {n : P} (hno : ∀ k, ∀ q ∈ L0 k, ∀ μ : ℝ, 0 < μ → q.1 ≠ (-μ) • n) :
    ∀ k, k ≠ a → ∀ q ∈ place L0 t k, ∀ μ : ℝ, 0 < μ → q.1 ≠ (-μ) • n := by
  intro k _ q hq μ hμ
  obtain ⟨q', hq', rfl⟩ := mem_shift_iff.1 hq
  exact hno k q' hq' μ hμ

theorem volume_place (k : ι) : volume (HSet (place L0 t k)) = volume (HSet (L0 k)) := by
  rw [place, hSet_shift, volume_shift]

theorem slice_shift (S : Set P) (t : P) (h : ℝ) :
    slice (Shift S t) (h + t 1) = (fun s => s + -t 0) ⁻¹' slice S h := by
  ext s
  simp only [slice, Shift, mem_setOf_eq, mem_preimage]
  have : (![s, h + t 1] : P) - t = ![s + -t 0, h] := by
    funext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [this]

theorem volume_slice_place (k : ι) (h : ℝ) :
    volume (slice (HSet (place L0 t k)) (h + t k 1)) = volume (slice (HSet (L0 k)) h) := by
  rw [place, hSet_shift, slice_shift, measure_preimage_add_right]

end Placed

theorem mem_interior_of_lt {L : RRep} {y : P} (h : ∀ q ∈ L, q.1 ⬝ᵥ y < q.2) :
    y ∈ interior (HSet L) := by
  set O : Set P := {y | ∀ q ∈ L, q.1 ⬝ᵥ y < q.2}
  have hO : IsOpen O := by
    simp only [O, setOf_forall]
    exact (List.finite_toSet L).isOpen_biInter fun q _ => isOpen_lt (by fun_prop) continuous_const
  have hsub : O ⊆ HSet L := fun z hz q hq => (hz q hq).le
  exact interior_maximal hsub hO h

theorem isBounded_slice {S : Set P} (hS : Bornology.IsBounded S) (h : ℝ) :
    Bornology.IsBounded (slice S h) := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨R, fun s hs => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := hR _ hs
  have h2 := norm_le_pi_norm (![s, h] : P) 0
  simp only [cons_val_zero] at h2
  linarith

/-- If an open interval is covered by intervals, its length is at most their total length. -/
theorem length_le_of_cover {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    (hlh : ∀ k ∈ S, lo k ≤ hi k) {α β : ℝ}
    (hcov : ∀ s ∈ Ioo α β, ∃ k ∈ S, s ∈ Icc (lo k) (hi k)) : β - α ≤ ∑ k ∈ S, (hi k - lo k) := by
  have h1 : volume (Ioo α β) ≤ volume (⋃ k ∈ S, Icc (lo k) (hi k)) :=
    measure_mono fun s hs => by
      obtain ⟨k, hk, hs⟩ := hcov s hs
      exact mem_biUnion hk hs
  have h2 := measure_biUnion_finset_le (μ := volume) S (fun k => Icc (lo k) (hi k))
  rw [Real.volume_Ioo] at h1
  simp only [Real.volume_Icc] at h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => sub_nonneg.2 (hlh k hk))] at h2
  have := (ENNReal.ofReal_le_ofReal_iff' (p := β - α)).1 (h1.trans h2)
  rcases this with h | h
  · exact h
  · linarith [Finset.sum_nonneg fun k hk => sub_nonneg.2 (hlh k hk)]

/-! ## The polygon `B₀` -/

theorem isBounded_B0 (W H T : ℝ) (hW : 0 ≤ W) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    Bornology.IsBounded (HSet (B0Rep W H T)) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨W + H + T + 14, fun y hy => ?_⟩
  rw [mem_B0] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i <;> simp only [Real.norm_eq_abs] <;> rw [abs_le] <;> constructor <;> simp <;>
    linarith

theorem base_subset_B0 {W H T : ℝ} (hH : 1 ≤ H) :
    HSet (baseRep W T) ⊆ HSet (B0Rep W H T) := by
  intro y hy
  rw [mem_base] at hy
  rw [mem_B0]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  refine ⟨h1, h2, ?_, ?_, ?_, h4, h5⟩ <;> linarith

/-- The part of `B₀` above the base, lifted by `e`, lies in any convex set containing the
lifted walls. -/
theorem top_subset {W H T e : ℝ} (hW : 0 < W) (hH : 0 < H) {U : Set P} (hU : Convex ℝ U)
    (hl : ∀ y ∈ HSet (wallLRep H), y + ![0, e] ∈ U)
    (hr : ∀ y ∈ HSet (wallRRep W H), y + ![0, e] ∈ U) :
    ∀ y ∈ HSet (B0Rep W H T), 0 ≤ y 1 → y + ![0, e] ∈ U := by
  intro y hy hy1
  rw [mem_B0] at hy
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hy
  by_cases hy0 : y 0 ≤ 0
  · exact hl y (mem_wallL.2 ⟨h1, hy0, hy1, by linarith⟩)
  by_cases hyW : W ≤ y 0
  · exact hr y (mem_wallR.2 ⟨h2, hyW, hy1, by linarith⟩)
  push Not at hy0 hyW
  have c00 := hl ![0, 0] (mem_wallL.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
  have c01 := hl ![0, H] (mem_wallL.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
  have c10 := hr ![W, 0] (mem_wallR.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
  have c11 := hr ![W, H] (mem_wallR.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith))
  have hθ : y 0 / W ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hW).2 hyW.le⟩
  have hη : y 1 / H ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hH).2 (by linarith)⟩
  have p0 := hU.add_smul_sub_mem c00 c10 hθ
  have p1 := hU.add_smul_sub_mem c01 c11 hθ
  have q := hU.add_smul_sub_mem p0 p1 hη
  convert q using 1
  funext i
  fin_cases i
  · simp; field_simp
  · simp; field_simp; ring

/-- **The frame cannot be lifted.** A convex set containing the base and the walls lifted by
`e > 0` is larger than `B₀`. -/
theorem lift_area {W H T e : ℝ} (hW : 0 < W) (hH : 2 ≤ H) (hT : 0 < T) (he : 0 < e)
    {U : Set P} (hU : Convex ℝ U) (hb : HSet (baseRep W T) ⊆ U)
    (hl : ∀ y ∈ HSet (wallLRep H), y + ![0, e] ∈ U)
    (hr : ∀ y ∈ HSet (wallRRep W H), y + ![0, e] ∈ U) :
    volume (HSet (B0Rep W H T)) < volume U := by
  set B0 := HSet (B0Rep W H T)
  set Bs := HSet (baseRep W T)
  set Tp : Set P := {y | y ∈ B0 ∧ 0 ≤ y 1}
  set TpE := Shift Tp ![0, e]
  set St : Set P := {y | -7 < y 0 ∧ y 0 < W + 7 ∧ 0 < y 1 ∧ y 1 < e}
  have hB0 : volume B0 < ⊤ := (isBounded_B0 W H T hW.le (by linarith) hT.le).measure_lt_top
  have hBs : volume Bs ≤ volume B0 := measure_mono (base_subset_B0 (by linarith))
  have hTp : volume Tp ≤ volume B0 := measure_mono fun y hy => hy.1
  have hcover : volume B0 ≤ volume Bs + volume Tp := by
    refine (measure_mono fun y hy => ?_).trans (measure_union_le Bs Tp)
    by_cases hy1 : 0 ≤ y 1
    · exact Or.inr ⟨hy, hy1⟩
    · left
      rw [mem_B0] at hy
      obtain ⟨h1, h2, -, -, -, h6, h7⟩ := hy
      exact mem_base.2 ⟨h1, h2, by linarith, h6, h7⟩
  have hSto : IsOpen St :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 1)).inter
          (isOpen_lt (continuous_apply 1) continuous_const)))
  have hStpos : 0 < volume St := hSto.measure_pos volume ⟨![W / 2, e / 2], by
    simp only [St, mem_setOf_eq]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
  have hTpc : IsClosed Tp := (isClosed_hSet _).inter (isClosed_le continuous_const (continuous_apply 1))
  have hTpE : MeasurableSet TpE := by
    simp only [TpE]
    rw [shift_eq]
    exact (hTpc.preimage (by fun_prop)).measurableSet
  have hd1 : Disjoint Bs TpE := by
    rw [Set.disjoint_left]
    intro y hy hy'
    have a1 := (mem_base.1 hy).2.2.1
    have a2 := hy'.2
    simp at a2
    linarith
  have hd2 : Disjoint (Bs ∪ TpE) St := by
    rw [Set.disjoint_left]
    rintro y (hy | hy) hy'
    · linarith [(mem_base.1 hy).2.2.1, hy'.2.2.1]
    · have a2 := hy.2
      simp at a2
      linarith [hy'.2.2.2]
  have hsub : Bs ∪ TpE ∪ St ⊆ U := by
    have htop := top_subset (T := T) hW (by linarith) hU hl hr
    rintro y ((hy | hy) | hy)
    · exact hb hy
    · have := htop _ hy.1 hy.2
      rwa [sub_add_cancel] at this
    · obtain ⟨h1, h2, h3, h4⟩ := hy
      have p0 : (![y 0, 0] : P) ∈ U := hb (mem_base.2 (by
        simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith))
      have p1 : (![y 0, 0] : P) + ![0, e] ∈ U :=
        htop _ (mem_B0.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith))
          (by simp)
      have q := hU.add_smul_sub_mem p0 p1 (t := y 1 / e) ⟨by positivity, (div_le_one he).2 h4.le⟩
      convert q using 1
      funext i
      fin_cases i
      · simp
      · simp; field_simp
  calc volume B0 ≤ volume Bs + volume Tp := hcover
    _ < volume Bs + volume Tp + volume St :=
        ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨(hBs.trans_lt hB0).ne, (hTp.trans_lt hB0).ne⟩)
          hStpos.ne'
    _ = volume (Bs ∪ TpE ∪ St) := by
        rw [measure_union hd2 hSto.measurableSet, measure_union hd1 hTpE, volume_shift]
    _ ≤ volume U := measure_mono hsub

/-! ## The frame lemma -/

/-- Hypotheses of the frame lemma on the template pieces `L0`: the base `b` and the walls `wl`,
`wr`, the heights `top`, `bot` of the pieces, horizontal cancellation leaving width `W` on top,
a total height of the other pieces below `T`, the areas, and the reserved slopes. -/
structure FrameHyp {ι : Type*} [Fintype ι] [DecidableEq ι] (W H T : ℝ) (L0 : ι → RRep) (b wl wr : ι)
    (top bot : ι → ℝ) : Prop where
  W0 : 0 < W
  H2 : 2 ≤ H
  T0 : 0 < T
  hb : L0 b = baseRep W T
  hwl : L0 wl = wallLRep H
  hwr : L0 wr = wallRRep W H
  bwl : b ≠ wl
  ne : ∀ k, (interior (HSet (L0 k))).Nonempty
  bdd : ∀ k, Bornology.IsBounded (HSet (L0 k))
  area : ∑ k, volume (HSet (L0 k)) ≤ volume (HSet (B0Rep W H T))
  top_le : ∀ k, ∀ y ∈ HSet (L0 k), y 1 ≤ top k
  top_eq : ∀ k, ∃ y ∈ HSet (L0 k), y 1 = top k
  bot_le : ∀ k, ∀ y ∈ HSet (L0 k), bot k ≤ y 1
  bot_eq : ∀ k, ∃ y ∈ HSet (L0 k), y 1 = bot k
  cancel : ∑ k, volume (slice (HSet (L0 k)) (bot k)) + ENNReal.ofReal W ≤
    ∑ k, volume (slice (HSet (L0 k)) (top k))
  ext_sum : ∑ k ∈ Finset.univ.erase b, (top k - bot k) < T
  normals : ∀ k, ∀ q ∈ L0 k, ∀ μ : ℝ, 0 < μ → q.1 ≠ μ • ![1, 5] ∧ q.1 ≠ μ • ![-1, 5] ∧
    q.1 ≠ μ • ![1, -7] ∧ q.1 ≠ μ • ![-1, -7]

/-- **The frame lemma** (first paragraph of the proof of `lem:uniquegrid`). If the pieces tile a
convex region with the base fixed, then the walls are fixed and the region is `B₀`. -/
theorem frame {ι : Type*} [Fintype ι] [DecidableEq ι] {W H T : ℝ} {L0 : ι → RRep} {b wl wr : ι}
    {top bot : ι → ℝ} (h : FrameHyp W H T L0 b wl wr top bot) {t : ι → P}
    (hd : Disj (place L0 t)) (hU : Convex ℝ (Union (place L0 t))) (ht : t b = 0) :
    t wl = 0 ∧ t wr = 0 ∧ Union (place L0 t) = HSet (B0Rep W H T) := by
  set U := Union (place L0 t) with hUdef
  have hW := h.W0
  have hH := h.H2
  have hT := h.T0
  have hmemU : ∀ k, ∀ y ∈ HSet (L0 k), y + t k ∈ U := fun k y hy =>
    mem_iUnion.2 ⟨k, add_mem_place hy⟩
  have hbU : ∀ y ∈ HSet (baseRep W T), y ∈ U := fun y hy => by
    have := hmemU b y (by rw [h.hb]; exact hy)
    rwa [ht, add_zero] at this
  have hwL : ∀ y ∈ HSet (wallLRep H), y + t wl ∈ U := fun y hy => hmemU wl y (by rw [h.hwl]; exact hy)
  have hwR : ∀ y ∈ HSet (wallRRep W H), y + t wr ∈ U := fun y hy =>
    hmemU wr y (by rw [h.hwr]; exact hy)
  /- The four reserved slopes are exposed. -/
  have hexp : ∀ (a : ι) (x n m : P) (c : ℝ), (n, c) ∈ L0 a → n ≠ 0 → n ⬝ᵥ x = c →
      (∀ q ∈ L0 a, q = (n, c) ∨ q.1 ⬝ᵥ x < q.2) → (∀ μ : ℝ, (-μ) • n = μ • m) →
      (∀ k, ∀ q ∈ L0 k, ∀ μ : ℝ, 0 < μ → q.1 ≠ μ • m) →
      ∀ z ∈ U, n ⬝ᵥ (z - (x + t a)) ≤ 0 := by
    intro a x n m c hq₀ hn hx hstrict hnm hno z hz
    have hf : OnFacet L0 a x n := onFacet_of_strict L0 hq₀ hn hx hstrict
    exact side_of_no_mate hd hU (onFacet_place hf)
      (no_mate_place fun k q hq μ hμ => by rw [hnm]; exact hno k q hq μ hμ) z hz
  have hbl : ∀ z ∈ U, -z 0 - 5 * z 1 ≤ 5 * T + 7 := by
    intro z hz
    have := hexp b ![-6, -T - 1 / 5] ![-1, -5] ![1, 5] (5 * T + 7) (by rw [h.hb]; simp [baseRep])
      (fun e => by simpa using congrFun e 0) (by rw [dot_vec]; simp only [v0, v1]; ring)
      (by
        rw [h.hb]
        intro q hq
        simp only [baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith))
      (fun μ => by funext i; fin_cases i <;> simp)
      (fun k q hq μ hμ => (h.normals k q hq μ hμ).1) z hz
    rw [ht, add_zero, dot_vec] at this
    simp only [Pi.sub_apply, v0, v1] at this
    linarith
  have hbr : ∀ z ∈ U, z 0 - 5 * z 1 ≤ 5 * T + W + 7 := by
    intro z hz
    have := hexp b ![W + 6, -T - 1 / 5] ![1, -5] ![-1, 5] (5 * T + W + 7)
      (by rw [h.hb]; simp [baseRep])
      (fun e => by simpa using congrFun e 0) (by rw [dot_vec]; simp only [v0, v1]; ring)
      (by
        rw [h.hb]
        intro q hq
        simp only [baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith))
      (fun μ => by funext i; fin_cases i <;> simp)
      (fun k q hq μ hμ => (h.normals k q hq μ hμ).2.1) z hz
    rw [ht, add_zero, dot_vec] at this
    simp only [Pi.sub_apply, v0, v1] at this
    linarith
  have hwl' : ∀ z ∈ U, -z 0 + 7 * z 1 ≤ 7 * H - t wl 0 + 7 * t wl 1 := by
    intro z hz
    have := hexp wl ![-7 / 2, H - 1 / 2] ![-1, 7] ![1, -7] (7 * H) (by rw [h.hwl]; simp [wallLRep])
      (fun e => by simpa using congrFun e 0) (by rw [dot_vec]; simp only [v0, v1]; ring)
      (by
        rw [h.hwl]
        intro q hq
        simp only [wallLRep, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith))
      (fun μ => by funext i; fin_cases i <;> simp)
      (fun k q hq μ hμ => (h.normals k q hq μ hμ).2.2.1) z hz
    rw [dot_vec] at this
    simp only [Pi.sub_apply, Pi.add_apply, v0, v1] at this
    linarith
  have hwr' : ∀ z ∈ U, z 0 + 7 * z 1 ≤ 7 * H + W + t wr 0 + 7 * t wr 1 := by
    intro z hz
    have := hexp wr ![W + 7 / 2, H - 1 / 2] ![1, 7] ![-1, -7] (7 * H + W)
      (by rw [h.hwr]; simp [wallRRep])
      (fun e => by simpa using congrFun e 0) (by rw [dot_vec]; simp only [v0, v1]; ring)
      (by
        rw [h.hwr]
        intro q hq
        simp only [wallRRep, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;>
          first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith))
      (fun μ => by funext i; fin_cases i <;> simp)
      (fun k q hq μ hμ => (h.normals k q hq μ hμ).2.2.2) z hz
    rw [dot_vec] at this
    simp only [Pi.sub_apply, Pi.add_apply, v0, v1] at this
    linarith
  /- The region does not extend beyond a vertical side of the base: that side would be covered by
  the other pieces, of total height less than `T`. -/
  have hcover : ∀ (c : ℝ) (n : P) (d : ℝ), (n, d) ∈ L0 b → n ≠ 0 → n 1 = 0 →
      (∀ s ∈ Ioo (-T) 0, n ⬝ᵥ ![c, s] = d ∧ ∀ q ∈ L0 b, q = (n, d) ∨ q.1 ⬝ᵥ ![c, s] < q.2) →
      ∀ z ∈ U, ¬ ∀ s ∈ Ioo (-T) 0, 0 < n ⬝ᵥ (z - ![c, s]) := by
    intro c n d hq₀ hn hn1 hfac z hz hzs
    have hcov : ∀ s ∈ Ioo (-T) 0, ∃ k ∈ Finset.univ.erase b,
        s ∈ Icc (bot k + t k 1) (top k + t k 1) := by
      intro s hs
      have hf := onFacet_place (t := t) (onFacet_of_strict L0 hq₀ hn (hfac s hs).1 (hfac s hs).2)
      rw [ht, add_zero] at hf
      obtain ⟨δ, hδ, hD⟩ := hf.disk
      obtain ⟨δ', hδ', hc⟩ := interior_of_beyond hU hδ
        (fun y hy hny => mem_iUnion.2 ⟨b, hD y hy hny⟩) hz (hzs s hs)
      obtain ⟨k, hkb, hxk, -⟩ := exists_mate hd hf (v := ![0, 1])
        (fun e => by simpa using congrFun e 1) (by rw [dot_two]; simp [hn1]) hδ' hc
      refine ⟨k, Finset.mem_erase.2 ⟨hkb, Finset.mem_univ _⟩, ?_⟩
      have hy := mem_place.1 hxk
      have h1 := h.bot_le k _ hy
      have h2 := h.top_le k _ hy
      simp only [Pi.sub_apply, v1] at h1 h2
      constructor <;> linarith
    have := length_le_of_cover (Finset.univ.erase b) (fun k => bot k + t k 1)
      (fun k => top k + t k 1) (fun k _ => by
        obtain ⟨y, hy, hy'⟩ := h.top_eq k
        have := h.bot_le k y hy
        linarith) hcov
    simp only [add_sub_add_right_eq_sub] at this
    linarith [h.ext_sum]
  have hleft : ∀ z ∈ U, -7 ≤ z 0 := by
    intro z hz
    by_contra hlt
    push Not at hlt
    refine hcover (-7) ![-1, 0] 7 (by rw [h.hb]; simp [baseRep])
      (fun e => by simpa using congrFun e 0) rfl (fun s hs => ⟨by rw [dot_vec]; simp only [v0, v1]; ring, ?_⟩)
      z hz (fun s _ => by rw [dot_vec]; simp only [Pi.sub_apply, v0, v1]; linarith)
    rw [h.hb]
    intro q hq
    simp only [baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith [hs.1, hs.2])
  have hright : ∀ z ∈ U, z 0 ≤ W + 7 := by
    intro z hz
    by_contra hlt
    push Not at hlt
    refine hcover (W + 7) ![1, 0] (W + 7) (by rw [h.hb]; simp [baseRep])
      (fun e => by simpa using congrFun e 0) rfl (fun s hs => ⟨by rw [dot_vec]; simp only [v0, v1]; ring, ?_⟩)
      z hz (fun s _ => by rw [dot_vec]; simp only [Pi.sub_apply, v0, v1]; linarith)
    rw [h.hb]
    intro q hq
    simp only [baseRep, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | (right; simp only [dot_vec, v0, v1]; linarith [hs.1, hs.2])
  /- Horizontal cancellation gives a top chord of length at least `W`. -/
  obtain ⟨kY, -, hkY⟩ := Finset.exists_max_image Finset.univ (fun k => top k + t k 1)
    ⟨b, Finset.mem_univ _⟩
  set Y := top kY + t kY 1 with hYdef
  have hYU : ∀ z ∈ U, z 1 ≤ Y := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    have h1 := h.top_le k _ (mem_place.1 hk)
    simp only [Pi.sub_apply] at h1
    linarith [hkY k (Finset.mem_univ _)]
  have hne' : ∀ k, (interior (HSet (place L0 t k))).Nonempty := fun k => by
    obtain ⟨y, hy⟩ := h.ne k
    exact ⟨y + t k, mem_interior_place.2 (by rwa [add_sub_cancel_right])⟩
  have hcan := horizontal_cancel hd hU hne' (fun k => top k + t k 1) (fun k => bot k + t k 1)
    (fun k y hy => by
      have := h.top_le k _ (mem_place.1 hy)
      simp only [Pi.sub_apply] at this
      linarith)
    (fun k => by
      obtain ⟨y, hy, hy'⟩ := h.top_eq k
      exact ⟨y + t k, add_mem_place hy, by simp [hy']⟩)
    (fun k y hy => by
      have := h.bot_le k _ (mem_place.1 hy)
      simp only [Pi.sub_apply] at this
      linarith)
    (fun k => by
      obtain ⟨y, hy, hy'⟩ := h.bot_eq k
      exact ⟨y + t k, add_mem_place hy, by simp [hy']⟩)
    Y (fun k => hkY k (Finset.mem_univ _)) ⟨kY, rfl⟩
  simp only [volume_slice_place] at hcan
  have hfin : ∑ k, volume (slice (HSet (L0 k)) (bot k)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ => ((isBounded_slice (h.bdd k) _).measure_lt_top).ne
  have hWs : ENNReal.ofReal W ≤ volume (slice U Y) :=
    ENNReal.le_of_add_le_add_left hfin (h.cancel.trans hcan)
  have hsl : slice U Y ⊆
      Icc (7 * Y - 7 * H + t wl 0 - 7 * t wl 1) (7 * H + W + t wr 0 + 7 * t wr 1 - 7 * Y) := by
    intro s hs
    have a1 := hwl' _ hs
    have a2 := hwr' _ hs
    simp only [v0, v1] at a1 a2
    constructor <;> linarith
  have hWab := hWs.trans (measure_mono hsl)
  rw [Real.volume_Icc] at hWab
  have hWab' := (ENNReal.ofReal_le_ofReal_iff'.1 hWab).resolve_right (not_le.2 hW)
  /- With the exposed wall slopes, the chord fixes the walls horizontally and at a common height. -/
  have hl0 : 0 ≤ t wl 0 := by
    have := hleft _ (hwL ![-7, 0] (mem_wallL.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)))
    simp only [Pi.add_apply, v0] at this
    linarith
  have hr0 : t wr 0 ≤ 0 := by
    have := hright _ (hwR ![W + 7, 0] (mem_wallR.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)))
    simp only [Pi.add_apply, v0] at this
    linarith
  have hYl : H + t wl 1 ≤ Y := by
    have := hYU _ (hwL ![0, H] (mem_wallL.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)))
    simp only [Pi.add_apply, v1] at this
    linarith
  have hYr : H + t wr 1 ≤ Y := by
    have := hYU _ (hwR ![W, H] (mem_wallR.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)))
    simp only [Pi.add_apply, v1] at this
    linarith
  have hl : t wl 0 = 0 := by linarith
  have hr : t wr 0 = 0 := by linarith
  have hee : t wr 1 = t wl 1 := by linarith
  have hY : Y = H + t wl 1 := by linarith
  /- The walls do not sink into the base. -/
  have he0 : 0 ≤ t wl 1 := by
    by_contra hneg
    push Not at hneg
    have heT : -T ≤ t wl 1 := by
      have := hbl _ (hwL ![-7, 0] (mem_wallL.2 (by simp only [v0, v1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)))
      simp only [Pi.add_apply, v0, v1] at this
      linarith
    set e := t wl 1 with hedef
    set δ := min (-e) 1 / 2 with hδdef
    have hδ0 : 0 < δ := div_pos (lt_min (by linarith) one_pos) two_pos
    have hδ1 : δ ≤ 1 / 2 := by have := min_le_right (-e) 1; linarith
    have hδe : δ < -e := by have := min_le_left (-e) 1; linarith
    have hyb : (![-1, e + δ] : P) ∈ interior (HSet (place L0 t b)) := by
      rw [mem_interior_place, ht, sub_zero, h.hb]
      apply mem_interior_of_lt
      simp only [baseRep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [dot_vec, v0, v1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have hyw : (![-1, e + δ] : P) ∈ interior (HSet (place L0 t wl)) := by
      rw [mem_interior_place, h.hwl]
      apply mem_interior_of_lt
      simp only [wallLRep, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [dot_vec, Pi.sub_apply, v0, v1, hl]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    exact Set.disjoint_left.1 (hd b wl h.bwl) hyb hyw
  have htwl : t wl = ![0, t wl 1] := by funext i; fin_cases i <;> simp [hl]
  have htwr : t wr = ![0, t wl 1] := by funext i; fin_cases i <;> simp [hr, hee]
  /- The walls are not lifted, by area. -/
  have he1 : t wl 1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hlt := lift_area hW hH hT hpos hU hbU (fun y hy => htwl ▸ hwL y hy)
      (fun y hy => htwr ▸ hwR y hy)
    have hle : volume U ≤ volume (HSet (B0Rep W H T)) :=
      calc volume U ≤ ∑ k, volume (HSet (place L0 t k)) := measure_iUnion_fintype_le _ _
        _ = ∑ k, volume (HSet (L0 k)) := by simp only [volume_place]
        _ ≤ _ := h.area
    exact absurd hlt (not_lt.2 hle)
  have he : t wl 1 = 0 := le_antisymm he1 he0
  have h00 : (![0, 0] : P) = 0 := by funext i; fin_cases i <;> rfl
  have twl0 : t wl = 0 := by rw [htwl, he, h00]
  have twr0 : t wr = 0 := by rw [htwr, he, h00]
  refine ⟨twl0, twr0, ?_⟩
  ext z
  constructor
  · intro hz
    rw [mem_B0]
    have a1 := hleft z hz
    have a2 := hright z hz
    have a3 := hYU z hz
    have a4 := hwl' z hz
    have a5 := hwr' z hz
    have a6 := hbl z hz
    have a7 := hbr z hz
    refine ⟨a1, a2, ?_, ?_, ?_, a6, a7⟩ <;> linarith
  · intro hz
    by_cases hz1 : 0 ≤ z 1
    · have := top_subset hW (by linarith) hU (e := 0)
        (fun y hy => by rw [h00]; simpa [twl0] using hwL y hy)
        (fun y hy => by rw [h00]; simpa [twr0] using hwR y hy) z hz hz1
      rwa [h00, add_zero] at this
    · apply hbU
      rw [mem_B0] at hz
      obtain ⟨a1, a2, -, -, -, a6, a7⟩ := hz
      exact mem_base.2 ⟨a1, a2, by linarith, a6, a7⟩

end

end Hull.Cham

#print axioms Hull.Cham.frame
