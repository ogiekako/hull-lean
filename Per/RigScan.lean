import Per.Chord

/-!
# Scanning a nearly tiled grid in the `L¹` sense

Cells `F k` (`k : Cell D`) are nearly unit boxes (`Boxy`): `F k` lies in its box `[lo k, hi k]`,
which is within `β` of the unit box at `k`, and contains that box shrunk by `γ` across either axis.
Translate the cells by `T k` and suppose that their covering multiplicity is within `E` of the
indicator of a box in `L¹` (`Err`). A line avoiding thin bands near the edges of all cells
(`Bad`) cuts every cell it meets in a full width (`dev_line`), and by Fubini some such line through
any band has a small one-dimensional error (`good_line`).

* `exists_pos`, `pos_injective`, `pos_bijective`: every translated cell has its lower corner
  within `ρ = 12 E + 2 β |Cell D|` of an integer point of the box, and these points are distinct.
* `not_frac`: a box whose width along a scanning direction is far from the integers is not nearly
  tiled.
* `exact`: if the integer points are the template positions, the translations are at most `12 E`.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Nearly unit boxes. -/
structure Boxy (D : Fin 2 → ℕ) (lo hi : Cell D → Fin 2 → ℝ) (β γ : ℝ) (F : Cell D → Set P) :
    Prop where
  near_lo : ∀ k c, |lo k c - (k c : ℕ)| ≤ β
  near_hi : ∀ k c, |hi k c - ((k c : ℕ) + 1)| ≤ β
  band : ∀ k c (x : P), lo k c ≤ x c → x c ≤ hi k c → lo k c.rev + γ ≤ x c.rev →
    x c.rev ≤ hi k c.rev - γ → x ∈ F k
  box : ∀ k (x : P), x ∈ F k → ∀ c, lo k c ≤ x c ∧ x c ≤ hi k c
  meas : ∀ k, MeasurableSet (F k)
  β0 : 0 ≤ β
  γ0 : 0 ≤ γ
  β1 : β ≤ 1 / 100
  γ1 : γ ≤ 1 / 100

/-- The translated cells. -/
def Tr {D : Fin 2 → ℕ} (F : Cell D → Set P) (T : Cell D → P) (k : Cell D) : Set P :=
  {x | x - T k ∈ F k}

/-- The heights of the lines that meet some cell near one of its edges. -/
def Bad {D : Fin 2 → ℕ} (lo hi : Cell D → Fin 2 → ℝ) (γ : ℝ) (T : Cell D → P) (c : Fin 2) :
    Set ℝ :=
  ⋃ k, (Icc (T k c.rev + lo k c.rev) (T k c.rev + lo k c.rev + γ) ∪
    Icc (T k c.rev + hi k c.rev - γ) (T k c.rev + hi k c.rev))

/-- The cells met by the line at height `y` across the axis `c`. -/
def lineS {D : Fin 2 → ℕ} (lo hi : Cell D → Fin 2 → ℝ) (γ : ℝ) (T : Cell D → P) (c : Fin 2)
    (y : ℝ) : Finset (Cell D) :=
  Finset.univ.filter fun k => lo k c.rev + γ < y - T k c.rev ∧ y - T k c.rev < hi k c.rev - γ

namespace Boxy

variable {D : Fin 2 → ℕ} {lo hi : Cell D → Fin 2 → ℝ} {β γ : ℝ} {F : Cell D → Set P}
  (h : Boxy D lo hi β γ F) (T : Cell D → P)
include h

theorem width (k : Cell D) (c : Fin 2) :
    1 - 2 * β ≤ hi k c - lo k c ∧ hi k c - lo k c ≤ 1 + 2 * β := by
  have h1 := abs_le.1 (h.near_lo k c)
  have h2 := abs_le.1 (h.near_hi k c)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem measurableSet_Tr (k : Cell D) : MeasurableSet (Tr F T k) :=
  (h.meas k).preimage (measurable_id.sub_const _)

/-- A line well inside the band of a cell cuts it in its full width. -/
theorem sec_in {k : Cell D} {c : Fin 2} {y : ℝ}
    (h1 : lo k c.rev + γ ≤ y - T k c.rev) (h2 : y - T k c.rev ≤ hi k c.rev - γ) (s : ℝ) :
    pt c s y ∈ Tr F T k ↔ s ∈ Icc (lo k c + T k c) (lo k c + T k c + (hi k c - lo k c)) := by
  simp only [Tr, mem_setOf_eq, mem_Icc]
  have e1 : (pt c s y - T k) c = s - T k c := by simp
  have e2 : (pt c s y - T k) c.rev = y - T k c.rev := by simp
  constructor
  · intro hx
    have := h.box k _ hx c
    rw [e1] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨hs1, hs2⟩
    exact h.band k c _ (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; exact h1)
      (by rw [e2]; exact h2)

/-- A line outside the band of a cell misses it. -/
theorem sec_out {k : Cell D} {c : Fin 2} {y : ℝ}
    (hz : y - T k c.rev < lo k c.rev ∨ hi k c.rev < y - T k c.rev) (s : ℝ) :
    pt c s y ∉ Tr F T k := by
  intro hx
  have := h.box k _ hx c.rev
  have e2 : (pt c s y - T k) c.rev = y - T k c.rev := by simp
  rw [e2] at this
  rcases hz with hz | hz <;> linarith [this.1, this.2]

omit h in
theorem measurableSet_bad (c : Fin 2) : MeasurableSet (Bad lo hi γ T c) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc.union measurableSet_Icc

theorem volume_bad (c : Fin 2) :
    volume (Bad lo hi γ T c) ≤ ENNReal.ofReal (2 * γ * Fintype.card (Cell D)) := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hγ := h.γ0
  have hk : ∀ k : Cell D, volume (Icc (T k c.rev + lo k c.rev) (T k c.rev + lo k c.rev + γ) ∪
      Icc (T k c.rev + hi k c.rev - γ) (T k c.rev + hi k c.rev)) ≤ ENNReal.ofReal (2 * γ) := by
    intro k
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by linarith), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

omit h in
theorem tri {c : Fin 2} {y : ℝ} (hy : y ∉ Bad lo hi γ T c) (k : Cell D) :
    (lo k c.rev + γ < y - T k c.rev ∧ y - T k c.rev < hi k c.rev - γ) ∨
      (y - T k c.rev < lo k c.rev ∨ hi k c.rev < y - T k c.rev) := by
  simp only [Bad, mem_iUnion, not_exists, mem_union, mem_Icc, not_or, not_and_or, not_le] at hy
  obtain ⟨h1, h2⟩ := hy k
  rcases h1 with h1 | h1
  · right; left; linarith
  · rcases h2 with h2 | h2
    · left; constructor <;> linarith
    · right; right; linarith

/-- On a line avoiding `Bad`, the multiplicity is the counting function of full chords. -/
theorem dev_line {G : Set P} {c : Fin 2} {y L : ℝ} (hy : y ∉ Bad lo hi γ T c)
    (hG : ∀ s, pt c s y ∈ G ↔ s ∈ Icc 0 L) (s : ℝ) :
    dev (Tr F T) G (pt c s y) = ENNReal.ofReal |cnt (lineS lo hi γ T c y)
      (fun k => lo k c + T k c) (fun k => hi k c - lo k c) s - ind1 (Icc 0 L) s| := by
  classical
  unfold dev
  have e1 : mult (Tr F T) (pt c s y) = cnt (lineS lo hi γ T c y)
      (fun k => lo k c + T k c) (fun k => hi k c - lo k c) s := by
    unfold mult cnt lineS
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp only [ind1, Set.indicator_apply, h.sec_in T hk.1.le hk.2.le s]
    · rcases tri T hy k with hk' | hk'
      · exact absurd hk' hk
      · simp [h.sec_out T hk' s]
  have e2 : G.indicator (fun _ => (1 : ℝ)) (pt c s y) = ind1 (Icc 0 L) s := by
    simp only [ind1, Set.indicator_apply, hG s]
  rw [e1, e2]

/-- **A good line** through the band `(a, b)`. -/
theorem good_line {G : Set P} (hGm : MeasurableSet G) {E : ℝ}
    (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 ≤ E) (c : Fin 2) {a b K : ℝ} (hK : 0 ≤ K)
    (hKE : E < K * (b - a - 2 * γ * Fintype.card (Cell D))) :
    ∃ y ∈ Ioo a b, y ∉ Bad lo hi γ T c ∧ ∫⁻ s, dev (Tr F T) G (pt c s y) ≤ ENNReal.ofReal K := by
  have hm : Measurable (dev (Tr F T) G) := by
    unfold dev mult
    exact (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun k _ =>
      measurable_ind (h.measurableSet_Tr T k)).sub (measurable_ind hGm))).ennreal_ofReal
  exact exists_line_fn c hm hE (measurableSet_bad T c) (h.volume_bad T c)
    (by have := h.γ0; positivity) hK hE0 hKE

end Boxy

/-! ## One line -/

section Line

variable {ι : Type*} {S : Finset ι} {p w : ι → ℝ} {L K : ℝ}
  (hE : ∫⁻ s, ENNReal.ofReal |cnt S p w s - ind1 (Icc 0 L) s| ≤ ENNReal.ofReal K)
include hE

theorem left_ge (hK : 0 ≤ K) {k : ι} (hk : k ∈ S) (hKw : K < w k) : -K ≤ p k := by
  by_contra hc
  push Not at hc
  have h1 := outside_le hE hk (Iio 0) (by
    rw [Set.disjoint_left]; intro s hs hs'; exact absurd hs'.1 (not_le.2 hs))
  have hsub : Ioo (p k) (min 0 (p k + w k)) ⊆ Icc (p k) (p k + w k) ∩ Iio 0 := fun s hs =>
    ⟨⟨hs.1.le, hs.2.le.trans (min_le_right _ _)⟩, hs.2.trans_le (min_le_left _ _)⟩
  have := (measure_mono hsub).trans h1
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff hK] at this
  rcases min_cases 0 (p k + w k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith

theorem right_le (hK : 0 ≤ K) {k : ι} (hk : k ∈ S) (hKw : K < w k) : p k + w k ≤ L + K := by
  by_contra hc
  push Not at hc
  have h1 := outside_le hE hk (Ioi L) (by
    rw [Set.disjoint_left]; intro s hs hs'; exact absurd hs'.2 (not_le.2 hs))
  have hsub : Ioo (max L (p k)) (p k + w k) ⊆ Icc (p k) (p k + w k) ∩ Ioi L := fun s hs =>
    ⟨⟨(le_max_right _ _).trans hs.1.le, hs.2.le⟩, (le_max_left _ _).trans_lt hs.1⟩
  have := (measure_mono hsub).trans h1
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff hK] at this
  rcases max_cases L (p k) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith

/-- The total length of the chords is within `K` of `L` (for `L ≥ 0`). -/
theorem sum_near (hL : 0 ≤ L) (hw : ∀ k ∈ S, 0 ≤ w k) (hK : 0 ≤ K) :
    |∑ k ∈ S, w k - L| ≤ K := by
  have h1 := sum_vol_le hE univ
  have h2 := vol_le_sum hE univ
  simp only [inter_univ, Real.volume_Icc, sub_zero, add_sub_cancel_left] at h1 h2
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => hw k hk), ← ENNReal.ofReal_add hL hK,
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => hw k hk),
    ← ENNReal.ofReal_add (Finset.sum_nonneg hw) hK,
    ENNReal.ofReal_le_ofReal_iff (by linarith [Finset.sum_nonneg hw])] at h2
  rw [abs_le]; constructor <;> linarith

end Line

/-- Lengths near one add up to near their number. -/
theorem sum_near_card {ι : Type*} (A : Finset ι) (w : ι → ℝ) {β : ℝ}
    (hw : ∀ k ∈ A, 1 - 2 * β ≤ w k ∧ w k ≤ 1 + 2 * β) :
    |∑ k ∈ A, w k - A.card| ≤ 2 * β * A.card := by
  have h1 : ∑ k ∈ A, w k ≤ ∑ k ∈ A, (1 + 2 * β) := Finset.sum_le_sum fun k hk => (hw k hk).2
  have h2 : ∑ k ∈ A, (1 - 2 * β) ≤ ∑ k ∈ A, w k := Finset.sum_le_sum fun k hk => (hw k hk).1
  simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

namespace Boxy

variable {D : Fin 2 → ℕ} {lo hi : Cell D → Fin 2 → ℝ} {β γ : ℝ} {F : Cell D → Set P}
  (h : Boxy D lo hi β γ F) {T : Cell D → P} {G : Set P} {E : ℝ}
include h

/-- The good line through the middle third of a cell. -/
theorem mid_line (hGm : MeasurableSet G) (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 < E)
    (hγc : 2 * γ * Fintype.card (Cell D) ≤ 1 / 30) (k : Cell D) (c : Fin 2) :
    ∃ y, T k c.rev + lo k c.rev + 1 / 3 < y ∧ y < T k c.rev + lo k c.rev + 2 / 3 ∧
      y ∉ Bad lo hi γ T c ∧ k ∈ lineS lo hi γ T c y ∧
      ∫⁻ s, dev (Tr F T) G (pt c s y) ≤ ENNReal.ofReal (4 * E) := by
  obtain ⟨y, hy, hyb, hyK⟩ := h.good_line T hGm hE hE0.le c (a := T k c.rev + lo k c.rev + 1 / 3)
    (b := T k c.rev + lo k c.rev + 2 / 3) (K := 4 * E) (by linarith) (by nlinarith)
  refine ⟨y, hy.1, hy.2, hyb, ?_, hyK⟩
  have hw := h.width k c.rev
  have := h.γ1; have := h.β1
  simp only [lineS, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> linarith [hy.1, hy.2]

/-- **Positions.** Inside the box `[0, D 0] × [0, D 1]`, every cell has its lower corner near an
integer point of the grid. -/
theorem exists_pos (hGm : MeasurableSet G) (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 < E)
    (hE1 : E ≤ 1 / 100) (hγc : 2 * γ * Fintype.card (Cell D) ≤ 1 / 30)
    (hβc : 2 * β * Fintype.card (Cell D) ≤ 1 / 30)
    (hG : ∀ c y s, pt c s y ∈ G ↔ (y ∈ Icc 0 (D c.rev : ℝ) ∧ s ∈ Icc 0 (D c : ℝ)))
    (k : Cell D) (c : Fin 2) :
    ∃ n : ℕ, n < D c ∧ |lo k c + T k c - n| ≤ 12 * E + 2 * β * Fintype.card (Cell D) := by
  classical
  obtain ⟨y, -, -, hyb, hk, hyK⟩ := h.mid_line hGm hE hE0 hγc k c
  set L : ℝ := if y ∈ Icc 0 (D c.rev : ℝ) then D c else -1 with hL
  have hGy : ∀ s, pt c s y ∈ G ↔ s ∈ Icc 0 L := by
    intro s
    rw [hG, hL]
    split_ifs with hy
    · simp [hy]
    · simp only [hy, false_and, false_iff, mem_Icc, not_and, not_le]
      intro hs; linarith
  have hline : ∫⁻ s, ENNReal.ofReal |cnt (lineS lo hi γ T c y) (fun k => lo k c + T k c)
      (fun k => hi k c - lo k c) s - ind1 (Icc 0 L) s| ≤ ENNReal.ofReal (4 * E) := by
    refine le_trans (le_of_eq ?_) hyK
    exact lintegral_congr fun s => (h.dev_line T hyb hGy s).symm
  have hw := h.width k c
  have := h.β1
  have hKw : 4 * E < hi k c - lo k c := by linarith
  have h1 := left_ge hline (by linarith) hk hKw
  have h2 := right_le hline (by linarith) hk hKw
  have hL0 : L = D c := by
    rw [hL]; split_ifs with hy
    · rfl
    · exfalso; rw [hL, if_neg hy] at h2; linarith
  -- the chords to the left
  set A := (lineS lo hi γ T c y).filter (fun k' => lo k' c + T k' c < lo k c + T k c) with hA
  have hch := chord_L1 hline (fun k' _ => by linarith [(h.width k' c).1]) (by linarith) hk hKw
  have hcard := sum_near_card A (fun k' => hi k' c - lo k' c) (β := β)
    (fun k' _ => h.width k' c)
  have hAc : (A.card : ℝ) ≤ Fintype.card (Cell D) := by exact_mod_cast Finset.card_le_univ A
  have hβ0 := h.β0
  have hρ : |lo k c + T k c - A.card| ≤ 12 * E + 2 * β * Fintype.card (Cell D) := by
    have e1 := abs_le.1 hch
    have e2 := abs_le.1 hcard
    rw [abs_le]
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  refine ⟨A.card, ?_, hρ⟩
  have e := abs_le.1 hρ
  rw [hL0] at h2
  have : (A.card : ℝ) < D c := by linarith [e.1, e.2]
  exact_mod_cast this

/-- The position of a cell. -/
def pos (hGm : MeasurableSet G) (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 < E)
    (hE1 : E ≤ 1 / 100) (hγc : 2 * γ * Fintype.card (Cell D) ≤ 1 / 30)
    (hβc : 2 * β * Fintype.card (Cell D) ≤ 1 / 30)
    (hG : ∀ c y s, pt c s y ∈ G ↔ (y ∈ Icc 0 (D c.rev : ℝ) ∧ s ∈ Icc 0 (D c : ℝ)))
    (k : Cell D) : Cell D := fun c =>
  ⟨Classical.choose (h.exists_pos hGm hE hE0 hE1 hγc hβc hG k c),
    (Classical.choose_spec (h.exists_pos hGm hE hE0 hE1 hγc hβc hG k c)).1⟩

variable (hGm : MeasurableSet G) (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 < E)
    (hE1 : E ≤ 1 / 100) (hγc : 2 * γ * Fintype.card (Cell D) ≤ 1 / 30)
    (hβc : 2 * β * Fintype.card (Cell D) ≤ 1 / 30)
    (hG : ∀ c y s, pt c s y ∈ G ↔ (y ∈ Icc 0 (D c.rev : ℝ) ∧ s ∈ Icc 0 (D c : ℝ)))

theorem pos_spec (k : Cell D) (c : Fin 2) :
    |lo k c + T k c - ((h.pos hGm hE hE0 hE1 hγc hβc hG k c : ℕ) : ℝ)| ≤
      12 * E + 2 * β * Fintype.card (Cell D) :=
  (Classical.choose_spec (h.exists_pos hGm hE hE0 hE1 hγc hβc hG k c)).2

/-- A translated cell contains the square of side `1/2` in the middle of its position. -/
theorem mid_sub (k : Cell D) {n : Cell D}
    (hn : ∀ c, |lo k c + T k c - ((n c : ℕ) : ℝ)| ≤ 12 * E + 2 * β * Fintype.card (Cell D))
    (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4) :
    Icc (fun c => ((n c : ℕ) : ℝ) + 1 / 4) (fun c => ((n c : ℕ) : ℝ) + 3 / 4) ⊆ Tr F T k := by
  intro x hx
  have hx1 := hx.1
  have hx2 := hx.2
  have hw0 := h.width k 0
  have hw1 := h.width k 1
  have hγ := h.γ0
  have e0 := abs_le.1 (hn 0)
  have e1 := abs_le.1 (hn 1)
  have a0 := hx1 0; have a1 := hx1 1; have b0 := hx2 0; have b1 := hx2 1
  simp only at a0 a1 b0 b1
  refine h.band k 0 _ ?_ ?_ ?_ ?_ <;>
    simp only [Pi.sub_apply, show (0 : Fin 2).rev = 1 from rfl] <;> linarith

theorem pos_injective (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4) :
    Function.Injective (h.pos hGm hE hE0 hE1 hγc hβc hG) := by
  classical
  intro k k' hkk
  by_contra hne
  set n := h.pos hGm hE hE0 hE1 hγc hβc hG k
  set Q := Icc (fun c => ((n c : ℕ) : ℝ) + 1 / 4) (fun c => ((n c : ℕ) : ℝ) + 3 / 4) with hQ
  have hQk : Q ⊆ Tr F T k := h.mid_sub k (fun c => h.pos_spec hGm hE hE0 hE1 hγc hβc hG k c)
    hsmall
  have hQk' : Q ⊆ Tr F T k' := h.mid_sub k' (fun c => by
    have := h.pos_spec hGm hE hE0 hE1 hγc hβc hG k' c
    rwa [← hkk] at this) hsmall
  have hvol : volume Q = ENNReal.ofReal (1 / 4) := by
    rw [hQ, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hle : volume Q ≤ Err (Tr F T) G := by
    rw [← lintegral_indicator_one measurableSet_Icc]
    unfold Err
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      unfold dev
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hm : 2 ≤ mult (Tr F T) x := by
        unfold mult
        have hsub : ({k, k'} : Finset (Cell D)) ⊆ Finset.univ := Finset.subset_univ _
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          ind_nonneg _ _)
        rw [Finset.sum_pair hne, Set.indicator_of_mem (hQk hx), Set.indicator_of_mem (hQk' hx)]
        norm_num
      have := ind_le_one G x
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [← hQ, Set.indicator_of_notMem hx]; exact bot_le
  have := (hvol.symm.le.trans hle).trans hE
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
  linarith

theorem pos_bijective (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4) :
    Function.Bijective (h.pos hGm hE hE0 hE1 hγc hβc hG) :=
  Finite.injective_iff_bijective.1 (h.pos_injective hGm hE hE0 hE1 hγc hβc hG hsmall)

omit hE1 hγc hβc hG in
include hGm hE hE0 in
/-- **A width far from the integers.** If the sections of `G` along `c` are `[0, L]` over a band
of heights, and `L` is far from the integers, the cells do not nearly tile `G`. -/
theorem not_frac (c : Fin 2) {a b L : ℝ} (hab : 1 / 2 ≤ b - a - 2 * γ * Fintype.card (Cell D))
    (hGab : ∀ y ∈ Icc a b, ∀ s, pt c s y ∈ G ↔ s ∈ Icc 0 L) (hL0 : 0 ≤ L)
    (hfar : ∀ n : ℕ, 4 * E + 2 * β * Fintype.card (Cell D) < |L - n|) : False := by
  classical
  obtain ⟨y, hy, hyb, hyK⟩ := h.good_line T hGm hE hE0.le c (a := a) (b := b) (K := 4 * E)
    (by linarith) (by nlinarith)
  have hGy := hGab y ⟨hy.1.le, hy.2.le⟩
  have hline : ∫⁻ s, ENNReal.ofReal |cnt (lineS lo hi γ T c y) (fun k => lo k c + T k c)
      (fun k => hi k c - lo k c) s - ind1 (Icc 0 L) s| ≤ ENNReal.ofReal (4 * E) := by
    refine le_trans (le_of_eq ?_) hyK
    exact lintegral_congr fun s => (h.dev_line T hyb hGy s).symm
  have := h.β1
  have hs := sum_near hline hL0 (fun k _ => by linarith [(h.width k c).1]) (by linarith)
  have hc := sum_near_card (lineS lo hi γ T c y) (fun k => hi k c - lo k c) (β := β)
    (fun k _ => h.width k c)
  have hSc : ((lineS lo hi γ T c y).card : ℝ) ≤ Fintype.card (Cell D) := by
    exact_mod_cast Finset.card_le_univ _
  have hβ0 := h.β0
  have := hfar (lineS lo hi γ T c y).card
  have e1 := abs_le.1 hs
  have e2 := abs_le.1 hc
  have : |L - ((lineS lo hi γ T c y).card : ℝ)| ≤ 4 * E + 2 * β * Fintype.card (Cell D) := by
    rw [abs_le]; constructor <;> nlinarith
  linarith

omit hβc in
include hGm hE hE0 hE1 hγc hG in
/-- **Exact positions.** If every cell sits near its template position and the template cells of
a row (column) end where the next begins, the translations are at most `12 E`. -/
theorem exact {ρ : ℝ} (hid : ∀ k c, |lo k c + T k c - (k c : ℕ)| ≤ ρ)
    (hρ : 2 * ρ + γ + 2 * β < 1 / 3)
    (hline : ∀ k c, lo k c = ∑ k' ∈ Finset.univ.filter
      (fun k' : Cell D => k' c.rev = k c.rev ∧ k' c < k c), (hi k' c - lo k' c))
    (k : Cell D) (c : Fin 2) : |T k c| ≤ 12 * E := by
  classical
  obtain ⟨y, hy1, hy2, hyb, hk, hyK⟩ := h.mid_line hGm hE hE0 hγc k c
  have hβ0 := h.β0
  have hγ0 := h.γ0
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hid k c)
  have hkr := abs_le.1 (hid k c.rev)
  have hkc := abs_le.1 (hid k c)
  have hkD : ((k c.rev : ℕ) : ℝ) + 1 ≤ D c.rev := by exact_mod_cast (k c.rev).isLt
  have hGy : ∀ s, pt c s y ∈ G ↔ s ∈ Icc 0 (D c : ℝ) := by
    intro s
    rw [hG]
    have : y ∈ Icc 0 (D c.rev : ℝ) := ⟨by
      have : (0 : ℝ) ≤ (k c.rev : ℕ) := Nat.cast_nonneg _
      linarith, by linarith⟩
    simp [this]
  have hl : ∫⁻ s, ENNReal.ofReal |cnt (lineS lo hi γ T c y) (fun k => lo k c + T k c)
      (fun k => hi k c - lo k c) s - ind1 (Icc 0 (D c : ℝ)) s| ≤ ENNReal.ofReal (4 * E) := by
    refine le_trans (le_of_eq ?_) hyK
    exact lintegral_congr fun s => (h.dev_line T hyb hGy s).symm
  -- the cells on the line are those of the row of `k`
  have hrow : lineS lo hi γ T c y = Finset.univ.filter (fun k' : Cell D => k' c.rev = k c.rev) := by
    ext k'
    simp only [lineS, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk'r := abs_le.1 (hid k' c.rev)
    have hw' := h.width k' c.rev
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hlt
      · have : ((k' c.rev : ℕ) : ℝ) + 1 ≤ (k c.rev : ℕ) := by exact_mod_cast hlt
        linarith
      · have : ((k c.rev : ℕ) : ℝ) + 1 ≤ (k' c.rev : ℕ) := by exact_mod_cast hlt
        linarith
    · intro he
      rw [he] at hk'r
      constructor <;> linarith
  set A := (lineS lo hi γ T c y).filter (fun k' => lo k' c + T k' c < lo k c + T k c) with hA
  have hAeq : A = Finset.univ.filter (fun k' : Cell D => k' c.rev = k c.rev ∧ k' c < k c) := by
    ext k'
    rw [hA, hrow]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hk'c := abs_le.1 (hid k' c)
    constructor
    · rintro ⟨he, hlt⟩
      refine ⟨he, ?_⟩
      by_contra hge
      push Not at hge
      rcases hge.lt_or_eq with hgt | heq
      · have : ((k c : ℕ) : ℝ) + 1 ≤ (k' c : ℕ) := by exact_mod_cast hgt
        linarith
      · have : k' = k := cell_ext c heq.symm he
        rw [this] at hlt; exact lt_irrefl _ hlt
    · rintro ⟨he, hlt⟩
      refine ⟨he, ?_⟩
      have : ((k' c : ℕ) : ℝ) + 1 ≤ (k c : ℕ) := by exact_mod_cast hlt
      linarith
  have := h.β1
  have hw := h.width k c
  have hch := chord_L1 hl (fun k' _ => by linarith [(h.width k' c).1]) (by linarith) hk
    (by linarith [hE1])
  rw [← hA, hAeq, ← hline k c] at hch
  have := abs_le.1 hch
  rw [abs_le]; constructor <;> linarith

end Boxy

end

end Hull.Per
