import Per.PT

/-!
# The two pockets of the frame and the assignment of pieces to them

The frame of the perimeter reduction is the hexagon `frameK w N` (right side `x = 0`, top
`y = N`, bottom `y = N - 10 w`, left side `x = -w`, and two cuts of slopes `± 12/5` at the left
corners) together with a second copy translated by `v = (w + σ, q)`. Between the two copies lie
two triangular pockets: the top pocket `pkTop N` (`x ≥ 0`, `y ≤ N`, `12 x - 5 y ≤ 12 N`, equal to
`PT.pocket`) and the bottom pocket `pkBot w N` (`x ≥ 0`, `y ≥ N - 10 w`,
`12 x + 5 y ≤ 22 N - 50 w`). Both have legs `A = 17 N / 12` and `(12/5) A`.

* `pocket_of_box`: if a square of radius `ρ` around `y` meets neither interior of the two copies
  and satisfies the relaxed hull constraints `Hull6` (slack `ξ`), and `ρ > 4 (σ + |q| + ξ)`, then
  `y` lies in one of the two pockets.
* `pk_disj`: the two pockets are disjoint (for `0 < N`, `7 N ≤ w`).
* `sub_pocket_or`: a convex set inside the union of the pockets lies in one of them.
* `pocket_assign`: in a family of convex pieces with disjoint interiors inside the two pockets,
  a piece `b0` containing a right-angled chord triangle with legs `(1 - s) A`, `(1 - s) (12/5) A`
  (`s < 1/2`) and of area at least `(1 - s)²` times the bottom pocket lies in the bottom pocket,
  and every other piece of area more than `3 s` times the bottom pocket lies in the top pocket.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal

noncomputable section

/-! ## The frame, the pockets and the relaxed hull -/

/-- The frame hexagon with vertices `(-w, N - m A)`, `(-w + A, N)`, `(0, N)`, `(0, N - 10 w)`,
`(-w + A, N - 10 w)`, `(-w, N - 10 w + m A)` (`m = 12/5`, `A = 17 N / 12`). -/
def frameK (w N : ℝ) : RRep :=
  [(![1, 0], 0), (![0, 1], N), (![0, -1], 10 * w - N), (![-1, 0], w),
    (![-12, 5], 12 * w - 12 * N), (![-12, -5], 62 * w - 22 * N)]

/-- The top pocket: `x ≥ 0`, `y ≤ N`, `12 x - 5 y ≤ 12 N`. -/
def pkTop (N : ℝ) : RRep := [(![-1, 0], 0), (![0, 1], N), (![12, -5], 12 * N)]

/-- The bottom pocket: `x ≥ 0`, `y ≥ N - 10 w`, `12 x + 5 y ≤ 22 N - 50 w`. -/
def pkBot (w N : ℝ) : RRep := [(![-1, 0], 0), (![0, -1], 10 * w - N), (![12, 5], 22 * N - 50 * w)]

theorem PT.pocket_eq (π : PT) : π.pocket = pkTop π.N := rfl

/-- The supporting half-planes of the hull of the frame and its translate by `(w + σ, q)`,
relaxed by the slack `ξ`. -/
def Hull6 (w N σ q ξ : ℝ) (z : P) : Prop :=
  z 1 ≤ N + max 0 q + ξ ∧ N - 10 * w + min 0 q - ξ ≤ z 1 ∧ -w - ξ ≤ z 0 ∧ z 0 ≤ w + σ + ξ ∧
    -12 * z 0 + 5 * z 1 ≤ 12 * w - 12 * N + 13 * ξ ∧ -12 * z 0 - 5 * z 1 ≤ 62 * w - 22 * N + 13 * ξ

theorem mem_pkTop {N : ℝ} {y : P} :
    y ∈ HSet (pkTop N) ↔ 0 ≤ y 0 ∧ y 1 ≤ N ∧ 12 * y 0 - 5 * y 1 ≤ 12 * N := by
  simp only [HSet, pkTop, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

theorem mem_pkBot {w N : ℝ} {y : P} :
    y ∈ HSet (pkBot w N) ↔ 0 ≤ y 0 ∧ N - 10 * w ≤ y 1 ∧ 12 * y 0 + 5 * y 1 ≤ 22 * N - 50 * w := by
  simp only [HSet, pkBot, mem_setOf_eq, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, dot_vec]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Points where the six rows of the frame are strict are interior. -/
theorem mem_interior_frameK {w N : ℝ} {u : P} (h0 : u 0 < 0) (h1 : u 1 < N)
    (h2 : N - 10 * w < u 1) (h3 : -w < u 0) (h4 : -12 * u 0 + 5 * u 1 < 12 * w - 12 * N)
    (h5 : -12 * u 0 - 5 * u 1 < 62 * w - 22 * N) : u ∈ interior (HSet (frameK w N)) := by
  refine Cham.mem_interior_of_lt fun q hq => ?_
  simp only [frameK, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dot_vec] <;> linarith

/-- Interior points of a set give interior points of its translate. -/
theorem mem_interior_shift {S : Set P} {v z : P} (h : z - v ∈ interior S) :
    z ∈ interior (Shift S v) :=
  preimage_interior_subset_interior_preimage (f := fun x : P => x - v) (continuous_sub_right v) h

theorem add_vec0 (y : P) (a b : ℝ) : (y + ![a, b]) 0 = y 0 + a := by simp

theorem add_vec1 (y : P) (a b : ℝ) : (y + ![a, b]) 1 = y 1 + b := by simp

theorem box_coord {y : P} {a b ρ : ℝ} (ha : |a| < ρ) (hb : |b| < ρ) (i : Fin 2) :
    |(y + ![a, b]) i - y i| < ρ := by
  fin_cases i
  · simpa using ha
  · simpa using hb

/-! ## The pocket lemma -/

/-- **Pocket of a box.** A square of radius `ρ > 4 (σ + |q| + ξ)` around `y` that meets neither
interior of the frame and its translate by `v = (w + σ, q)` and satisfies the relaxed hull
constraints has its center in one of the two pockets. -/
theorem pocket_of_box {w N σ q ξ ρ : ℝ} (hσ : 0 ≤ σ) (hξ : 0 ≤ ξ) (hρ : 4 * (σ + |q| + ξ) < ρ)
    {v y : P} (hv0 : v 0 = w + σ) (hv1 : v 1 = q)
    (hbox : ∀ z : P, (∀ i, |z i - y i| < ρ) →
      z ∉ interior (HSet (frameK w N)) ∧ z ∉ interior (Shift (HSet (frameK w N)) v) ∧
      Hull6 w N σ q ξ z) :
    y ∈ HSet (pkTop N) ∨ y ∈ HSet (pkBot w N) := by
  have hq := abs_nonneg q
  have hq1 := le_abs_self q
  have hq2 := neg_abs_le q
  have hmax : max 0 q ≤ |q| := max_le hq hq1
  have hmin : -|q| ≤ min 0 q := le_min (by linarith) hq2
  have hρ0 : 0 < ρ := by linarith
  have hd : |ρ / 2| < ρ := by rw [abs_of_pos (by positivity)]; linarith
  have hnd : |-(ρ / 2)| < ρ := by rwa [abs_neg]
  have h00 : |(0 : ℝ)| < ρ := by simpa using hρ0
  obtain ⟨hA, -⟩ := (hbox _ (box_coord (y := y) h00 hd)).2.2
  obtain ⟨-, hB, -⟩ := (hbox _ (box_coord (y := y) h00 hnd)).2.2
  obtain ⟨-, -, hC, -, hE, hF⟩ := (hbox _ (box_coord (y := y) hnd h00)).2.2
  obtain ⟨-, -, -, hD, -⟩ := (hbox _ (box_coord (y := y) hd h00)).2.2
  simp only [add_vec0, add_vec1] at hA hB hC hD hE hF
  have hy := (hbox y fun i => by simpa using hρ0).1
  rcases lt_or_ge (y 0) 0 with hy0 | hy0
  · exact absurd (mem_interior_frameK hy0 (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)) hy
  rcases le_or_gt (12 * y 0 - 5 * y 1) (12 * N) with h1 | h1
  · exact Or.inl (mem_pkTop.2 ⟨hy0, by linarith, h1⟩)
  rcases le_or_gt (12 * y 0 + 5 * y 1) (22 * N - 50 * w) with h2 | h2
  · exact Or.inr (mem_pkBot.2 ⟨hy0, by linarith, h2⟩)
  have ht : |ρ / 4| < ρ := by rw [abs_of_pos (by positivity)]; linarith
  refine absurd (mem_interior_shift (mem_interior_frameK ?_ ?_ ?_ ?_ ?_ ?_))
    (hbox _ (box_coord (y := y) ht h00)).2.1 <;>
    simp only [Pi.sub_apply, add_vec0, add_vec1, hv0, hv1] <;> linarith

/-! ## One pocket per piece -/

theorem pk_disj {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) :
    Disjoint (HSet (pkTop N)) (HSet (pkBot w N)) := by
  rw [Set.disjoint_left]
  intro y h1 h2
  obtain ⟨a1, -, c1⟩ := mem_pkTop.1 h1
  obtain ⟨-, -, c2⟩ := mem_pkBot.1 h2
  linarith

/-- A convex set inside the union of the two pockets lies in one of them. -/
theorem sub_pocket_or {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) {S : Set P} (hS : Convex ℝ S)
    (h : S ⊆ HSet (pkTop N) ∪ HSet (pkBot w N)) :
    S ⊆ HSet (pkTop N) ∨ S ⊆ HSet (pkBot w N) :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected _ _ (isClosed_hSet _)
    (isClosed_hSet _) h (by rw [(pk_disj hN hw).inter_eq, inter_empty])

theorem pkBot_sub_ball {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) :
    HSet (pkBot w N) ⊆ Metric.closedBall (0 : P) (10 * w + 10 * N) := by
  intro y hy
  obtain ⟨h0, h1, h2⟩ := mem_pkBot.1 hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

theorem volume_pkBot_lt {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) :
    volume (HSet (pkBot w N)) < ⊤ :=
  (measure_mono (pkBot_sub_ball hN hw)).trans_lt measure_closedBall_lt_top

/-- A set containing the right-angled triangle with legs `(1 - s) A` and `(1 - s) (12/5) A`
(`A = 17 N / 12`, `s < 1/2`) is not inside the top pocket. -/
theorem not_sub_pkTop {N s : ℝ} (hN : 0 < N) (hs1 : s < 1 / 2) {S : Set P} {P1 : P}
    (hc0 : P1 ∈ S) (hc1 : P1 + ![(1 - s) * (17 * N / 12), 0] ∈ S)
    (hc2 : P1 + ![0, (1 - s) * (12 / 5) * (17 * N / 12)] ∈ S) : ¬S ⊆ HSet (pkTop N) := by
  intro h
  obtain ⟨a0, -, -⟩ := mem_pkTop.1 (h hc0)
  obtain ⟨-, -, a1⟩ := mem_pkTop.1 (h hc1)
  obtain ⟨-, a2, -⟩ := mem_pkTop.1 (h hc2)
  simp only [add_vec0, add_vec1] at a1 a2
  have := mul_pos hN (by linarith : (0 : ℝ) < 1 - 2 * s)
  linarith

/-- Two pieces with disjoint interiors inside `T` have total area at most that of `T`. -/
theorem volume_add_le {ι : Type*} [Fintype ι] {V : ι → RRep} (hdisj : Disj V) {k j : ι}
    (hkj : k ≠ j) {T : Set P} (hk : HSet (V k) ⊆ T) (hj : HSet (V j) ⊆ T) :
    volume (HSet (V k)) + volume (HSet (V j)) ≤ volume T := by
  rw [volume_hSet_eq_interior (V k), volume_hSet_eq_interior (V j),
    ← measure_union (hdisj k j hkj) isOpen_interior.measurableSet]
  exact measure_mono (union_subset (interior_subset.trans hk) (interior_subset.trans hj))

/-- **Pocket assignment.** -/
theorem pocket_assign {w N : ℝ} (hN : 0 < N) (hw : 7 * N ≤ w) {ι : Type*} [Fintype ι]
    (V : ι → RRep) (hdisj : Disj V) (hsub : ∀ k, HSet (V k) ⊆ HSet (pkTop N) ∪ HSet (pkBot w N))
    (b0 : ι) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) {P1 : P} (hc0 : P1 ∈ HSet (V b0))
    (hc1 : P1 + ![(1 - s) * (17 * N / 12), 0] ∈ HSet (V b0))
    (hc2 : P1 + ![0, (1 - s) * (12 / 5) * (17 * N / 12)] ∈ HSet (V b0))
    (hvol0 : ENNReal.ofReal ((1 - s) ^ 2) * volume (HSet (pkBot w N)) ≤ volume (HSet (V b0)))
    (hvol : ∀ k, k ≠ b0 →
      ENNReal.ofReal (3 * s) * volume (HSet (pkBot w N)) < volume (HSet (V k))) :
    HSet (V b0) ⊆ HSet (pkBot w N) ∧ ∀ k, k ≠ b0 → HSet (V k) ⊆ HSet (pkTop N) := by
  have hb0 : HSet (V b0) ⊆ HSet (pkBot w N) :=
    (sub_pocket_or hN hw (convex_hSet _) (hsub b0)).resolve_left
      (not_sub_pkTop hN hs1 hc0 hc1 hc2)
  refine ⟨hb0, fun k hk => (sub_pocket_or hN hw (convex_hSet _) (hsub k)).resolve_right
    fun hkb => ?_⟩
  set B := volume (HSet (pkBot w N))
  have hB : B ≠ ⊤ := (volume_pkBot_lt hN hw).ne
  have hlt := ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)
    (hvol k hk) hvol0
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hlt
  have hle : B ≤ ENNReal.ofReal (3 * s + (1 - s) ^ 2) * B :=
    le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (by nlinarith))
  exact absurd (hlt.trans_le ((volume_add_le hdisj hk hkb hb0).trans hle)) (lt_irrefl _)

end

end Hull.Per
