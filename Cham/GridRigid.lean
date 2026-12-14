import Cham.Tile

/-!
# Rigidity of a grid of nearly unit cells

The core of the uniqueness lemma for the zero tiling (`lem:uniquegrid` in the manuscript).
Cells indexed by `Cell D` are nearly unit boxes with their corners possibly cut. If translates of
them tile the box `[0, D 0] × [0, D 1]`, if every set of cells whose widths (heights) sum to the
width (height) of the box is a full row (column), and if consecutive cells along the first junction
lines are forced to move together, then no cell moves.

The proof follows the manuscript. A line that avoids thin bands near the horizontal edges of all
cells cuts them in full widths, so the left ends of the chords are sums of widths. Hence every cell
sits near an integer position. The positions are injective, the half-integer lines read off full
rows, and the first junction lines fix the order of the rows. Summing widths then gives the exact
positions.
-/

namespace Hull.Cham

open Set MeasureTheory Filter Topology

noncomputable section

/-! ## Chords of a partitioned interval -/

theorem interval_sum {ι : Type*} (S : Finset ι) (p w : ι → ℝ) {L a : ℝ} (ha0 : 0 ≤ a)
    (haL : a ≤ L) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hcov : ∀ s, 0 ≤ s → s ≤ L → ∃ k ∈ S, p k ≤ s ∧ s ≤ p k + w k)
    (hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ s, p k < s → s < p k + w k → p k' < s →
      s < p k' + w k' → False)
    (hlo : ∀ k ∈ S, 0 ≤ p k) (hA : ∀ k ∈ S, p k < a → p k + w k ≤ a) :
    a = ∑ k ∈ S.filter (fun k => p k < a), w k := by
  classical
  set A := S.filter (fun k => p k < a) with hAdef
  have hwA : ∀ k ∈ A, 0 ≤ w k := fun k hk => hw k (Finset.mem_filter.1 hk).1
  have hsum : ENNReal.ofReal (∑ k ∈ A, w k) = ∑ k ∈ A, ENNReal.ofReal (w k) :=
    ENNReal.ofReal_sum_of_nonneg hwA
  apply le_antisymm
  · have h1 : Ico 0 a ⊆ ⋃ k ∈ A, Icc (p k) (p k + w k) := by
      intro s ⟨hs0, hsa⟩
      obtain ⟨k, hk, h1, h2⟩ := hcov s hs0 (by linarith)
      exact mem_biUnion (Finset.mem_filter.2 ⟨hk, by linarith⟩) ⟨h1, h2⟩
    have h2 := (measure_mono (μ := volume) h1).trans
      (measure_biUnion_finset_le A fun k => Icc (p k) (p k + w k))
    simp only [Real.volume_Ico, sub_zero, Real.volume_Icc, add_sub_cancel_left] at h2
    rw [← hsum] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg hwA)).1 h2
  · have h1 : ⋃ k ∈ A, Ioo (p k) (p k + w k) ⊆ Icc 0 a := by
      intro s hs
      simp only [mem_iUnion] at hs
      obtain ⟨k, hk, hs1, hs2⟩ := hs
      obtain ⟨hkS, hka⟩ := Finset.mem_filter.1 hk
      exact ⟨by linarith [hlo k hkS], by linarith [hA k hkS hka]⟩
    have h2 := measure_mono (μ := volume) h1
    rw [measure_biUnion_finset] at h2
    · simp only [Real.volume_Ioo, add_sub_cancel_left, Real.volume_Icc, sub_zero] at h2
      rw [← hsum] at h2
      exact (ENNReal.ofReal_le_ofReal_iff ha0).1 h2
    · intro k hk k' hk' hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro s ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hdisj k (Finset.mem_filter.1 hk).1 k' (Finset.mem_filter.1 hk').1 hne s h1 h2 h3 h4
    · exact fun k _ => measurableSet_Ioo

/-- **Chords.** If closed intervals with disjoint interiors cover `[0, L]` inside it, the left end
of each is the total length of those to its left, and the lengths add up to `L`. -/
theorem chord {ι : Type*} (S : Finset ι) (p w : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ k ∈ S, 0 < w k) (hsub : ∀ k ∈ S, 0 ≤ p k ∧ p k + w k ≤ L)
    (hcov : ∀ s, 0 ≤ s → s ≤ L → ∃ k ∈ S, p k ≤ s ∧ s ≤ p k + w k)
    (hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' → ∀ s, p k < s → s < p k + w k → p k' < s →
      s < p k' + w k' → False) :
    (∀ k ∈ S, p k = ∑ k' ∈ S.filter (fun k' => p k' < p k), w k') ∧ ∑ k ∈ S, w k = L := by
  classical
  have hw' : ∀ k ∈ S, 0 ≤ w k := fun k hk => (hw k hk).le
  have hlo : ∀ k ∈ S, 0 ≤ p k := fun k hk => (hsub k hk).1
  refine ⟨fun k hk => ?_, ?_⟩
  · refine interval_sum S p w (hsub k hk).1 (by linarith [(hsub k hk).2, hw k hk]) hw' hcov
      hdisj hlo ?_
    intro k' hk' hlt
    by_contra hgt
    push Not at hgt
    have hne : k ≠ k' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hm : p k < min (p k + w k) (p k' + w k') := lt_min (by linarith [hw k hk]) hgt
    exact hdisj k hk k' hk' hne ((p k + min (p k + w k) (p k' + w k')) / 2) (by linarith)
      (by linarith [min_le_left (p k + w k) (p k' + w k')]) (by linarith)
      (by linarith [min_le_right (p k + w k) (p k' + w k')])
  · have h := interval_sum S p w (L := L) (a := L) hL (le_refl L) hw' hcov hdisj hlo
      (fun k hk _ => (hsub k hk).2)
    have e : S.filter (fun k => p k < L) = S :=
      Finset.filter_true_of_mem fun k hk => by linarith [(hsub k hk).2, hw k hk]
    rw [e] at h
    exact h.symm

/-! ## Cells and lines -/

/-- Cells of a grid with `D c` cells along the axis `c`. -/
abbrev Cell (D : Fin 2 → ℕ) := (c : Fin 2) → Fin (D c)

/-- The point with coordinate `s` along `c` and `y` along the other axis. -/
def pt (c : Fin 2) (s y : ℝ) : P := fun c' => if c' = c then s else y

theorem rev_ne (c : Fin 2) : c.rev ≠ c := by fin_cases c <;> decide

theorem eq_or_rev (c c' : Fin 2) : c' = c ∨ c' = c.rev := by
  fin_cases c <;> fin_cases c' <;> decide

@[simp] theorem pt_self (c : Fin 2) (s y : ℝ) : pt c s y c = s := by simp [pt]

@[simp] theorem pt_rev (c : Fin 2) (s y : ℝ) : pt c s y c.rev = y := by simp [pt, rev_ne]

/-- A cell from its two coordinates. -/
def mk2 {D : Fin 2 → ℕ} (a : Fin (D 0)) (b : Fin (D 1)) : Cell D := fun c =>
  match c with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

theorem exists_cell {D : Fin 2 → ℕ} (c : Fin 2) (i : Fin (D c)) (j : Fin (D c.rev)) :
    ∃ a : Cell D, a c = i ∧ a c.rev = j := by
  fin_cases c
  · exact ⟨mk2 i j, rfl, rfl⟩
  · exact ⟨mk2 j i, rfl, rfl⟩

theorem cell_ext {D : Fin 2 → ℕ} {j k : Cell D} (c : Fin 2) (h1 : j c = k c)
    (h2 : j c.rev = k c.rev) : j = k := by
  funext c'
  rcases eq_or_rev c c' with rfl | rfl
  · exact h1
  · exact h2

/-- Hypotheses of the grid rigidity lemma. `lo k c` and `hi k c` are the ends of the box of the
cell `k` along the axis `c`; `T k` is the cell and `t k` its translation. -/
structure GridHyp (D : Fin 2 → ℕ) (lo hi : Cell D → Fin 2 → ℝ) (β γ : ℝ) (T : Cell D → Set P)
    (t : Cell D → P) : Prop where
  two : ∀ c, 2 ≤ D c
  β0 : 0 ≤ β
  γ0 : 0 ≤ γ
  small : 20 * (((D 0 : ℝ) + 1) * ((D 1 : ℝ) + 1)) * (β + γ) < 1
  near_lo : ∀ k c, |lo k c - (k c : ℕ)| ≤ β
  near_hi : ∀ k c, |hi k c - ((k c : ℕ) + 1)| ≤ β
  line : ∀ k c, lo k c = ∑ k' ∈ Finset.univ.filter (fun k' : Cell D => k' c.rev = k c.rev ∧ k' c < k c),
    (hi k' c - lo k' c)
  subset : ∀ c (S : Finset (Cell D)), ∑ k ∈ S, (hi k c - lo k c) = D c →
    ∃ m, S = Finset.univ.filter (fun k : Cell D => k c.rev = m)
  band : ∀ k c, {x : P | lo k c ≤ x c ∧ x c ≤ hi k c ∧ lo k c.rev + γ ≤ x c.rev ∧
    x c.rev ≤ hi k c.rev - γ} ⊆ T k
  box : ∀ k, T k ⊆ {x | ∀ c, lo k c ≤ x c ∧ x c ≤ hi k c}
  disj : ∀ k k', k ≠ k' →
    Disjoint (interior (Shift (T k) (t k))) (interior (Shift (T k') (t k')))
  cover : ⋃ k, Shift (T k) (t k) = {x | ∀ c, 0 ≤ x c ∧ x c ≤ (D c : ℝ)}
  mate : ∀ c (a b : Cell D), (a c.rev : ℕ) = 0 → (b c.rev : ℕ) = 1 → (b c : ℕ) = a c + 1 →
    t a = t b

namespace GridHyp

variable {D : Fin 2 → ℕ} {lo hi : Cell D → Fin 2 → ℝ} {β γ : ℝ} {T : Cell D → Set P}
  {t : Cell D → P} (h : GridHyp D lo hi β γ T t)
include h

theorem width (k : Cell D) (c : Fin 2) :
    1 - 2 * β ≤ hi k c - lo k c ∧ hi k c - lo k c ≤ 1 + 2 * β := by
  have h1 := abs_le.1 (h.near_lo k c)
  have h2 := abs_le.1 (h.near_hi k c)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem β_small : 2 * β * ((D 0 : ℝ) + (D 1 : ℝ) + 1) < 1 / 10 := by
  have h0 : (0 : ℝ) ≤ D 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ D 1 := Nat.cast_nonneg _
  nlinarith [h.small, h.β0, h.γ0, mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h.β0,
    mul_nonneg h0 h.β0, mul_nonneg h1 h.β0, mul_nonneg (mul_nonneg h0 h1) h.γ0,
    mul_nonneg h0 h.γ0, mul_nonneg h1 h.γ0]

theorem γ_small : 2 * γ * (((D 0 : ℝ) * D 1) + 1) < 1 / 10 := by
  have h0 : (0 : ℝ) ≤ D 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ D 1 := Nat.cast_nonneg _
  nlinarith [h.small, h.β0, h.γ0, mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) h.β0,
    mul_nonneg h0 h.β0, mul_nonneg h1 h.β0, mul_nonneg (mul_nonneg h0 h1) h.γ0,
    mul_nonneg h0 h.γ0, mul_nonneg h1 h.γ0]

omit h in
theorem D_le (c : Fin 2) : (D c : ℝ) ≤ (D 0 : ℝ) + (D 1 : ℝ) := by
  have h0 : (0 : ℝ) ≤ D 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ D 1 := Nat.cast_nonneg _
  have : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases this with rfl | rfl <;> linarith

/-- The error of a position. -/
def err (D : Fin 2 → ℕ) (β : ℝ) : ℝ := 2 * β * ((D 0 : ℝ) + (D 1 : ℝ))

theorem err_small : err D β + 2 * β + γ < 1 / 10 := by
  have hs := h.small
  have h0 : (0 : ℝ) ≤ D 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ D 1 := Nat.cast_nonneg _
  have hb := h.β0
  have hg := h.γ0
  have key : 2 * β * ((D 0 : ℝ) + D 1 + 1) + γ ≤ 2 * (β + γ) * (((D 0 : ℝ) + 1) * ((D 1 : ℝ) + 1)) := by
    nlinarith [mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) hb, mul_nonneg (mul_nonneg h0 h1) hg,
      mul_nonneg h0 hg, mul_nonneg h1 hg]
  unfold err
  nlinarith

theorem err_nonneg : 0 ≤ err D β := by
  unfold err
  have h0 : (0 : ℝ) ≤ D 0 := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ D 1 := Nat.cast_nonneg _
  have := h.β0
  positivity

theorem mem_band {k : Cell D} {c : Fin 2} {x : P} (h1 : lo k c + t k c ≤ x c)
    (h2 : x c ≤ hi k c + t k c) (h3 : lo k c.rev + t k c.rev + γ ≤ x c.rev)
    (h4 : x c.rev ≤ hi k c.rev + t k c.rev - γ) : x ∈ Shift (T k) (t k) := by
  apply h.band k c
  simp only [Pi.sub_apply, mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem interior_band {k : Cell D} {c : Fin 2} {x : P} (h1 : lo k c + t k c < x c)
    (h2 : x c < hi k c + t k c) (h3 : lo k c.rev + t k c.rev + γ < x c.rev)
    (h4 : x c.rev < hi k c.rev + t k c.rev - γ) : x ∈ interior (Shift (T k) (t k)) := by
  set O : Set P := ({y | lo k c + t k c < y c} ∩ {y | y c < hi k c + t k c}) ∩
    ({y | lo k c.rev + t k c.rev + γ < y c.rev} ∩ {y | y c.rev < hi k c.rev + t k c.rev - γ})
  have hO : IsOpen O :=
    ((isOpen_lt continuous_const (continuous_apply c)).inter
      (isOpen_lt (continuous_apply c) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply c.rev)).inter
      (isOpen_lt (continuous_apply c.rev) continuous_const))
  exact interior_maximal (fun y hy => h.mem_band hy.1.1.le hy.1.2.le hy.2.1.le hy.2.2.le) hO
    ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

theorem mem_box {k : Cell D} {x : P} (hx : x ∈ Shift (T k) (t k)) (c : Fin 2) :
    lo k c + t k c ≤ x c ∧ x c ≤ hi k c + t k c := by
  have := h.box k hx c
  simp only [Pi.sub_apply] at this
  constructor <;> linarith [this.1, this.2]

theorem mem_G {k : Cell D} {x : P} (hx : x ∈ Shift (T k) (t k)) (c : Fin 2) :
    0 ≤ x c ∧ x c ≤ D c := by
  have : x ∈ ⋃ k, Shift (T k) (t k) := mem_iUnion.2 ⟨k, hx⟩
  rw [h.cover] at this
  exact this c

theorem γ_lt (k : Cell D) (c : Fin 2) : 3 * γ < hi k c - lo k c := by
  have := h.width k c
  have := h.err_small
  have := h.err_nonneg
  have := h.β0
  linarith

/-- Each translated cell lies in the big box. -/
theorem bounds (k : Cell D) (c : Fin 2) : 0 ≤ lo k c + t k c ∧ hi k c + t k c ≤ D c := by
  have hw := (h.width k c).1
  have := h.err_small
  have := h.err_nonneg
  have := h.β0
  have hγ := h.γ_lt k c.rev
  have hm := h.γ0
  set m := (lo k c.rev + hi k c.rev) / 2 + t k c.rev
  have h1 := h.mem_G (h.mem_band (k := k) (x := pt c (lo k c + t k c) m) (c := c) (by simp)
    (by simp; linarith [h.width k c]) (by simp [m]; linarith) (by simp [m]; linarith)) c
  have h2 := h.mem_G (h.mem_band (k := k) (x := pt c (hi k c + t k c) m) (c := c)
    (by simp; linarith [h.width k c]) (by simp) (by simp [m]; linarith) (by simp [m]; linarith)) c
  simp only [pt_self] at h1 h2
  exact ⟨h1.1, h2.2⟩

omit h in
/-- A height avoiding the thin bands along the top and bottom of every cell. -/
def Clean (lo hi : Cell D → Fin 2 → ℝ) (γ : ℝ) (t : Cell D → P) (c : Fin 2) (y : ℝ) : Prop :=
  ∀ k : Cell D, (lo k c.rev + t k c.rev + γ < y ∧ y < hi k c.rev + t k c.rev - γ) ∨
    (y < lo k c.rev + t k c.rev ∨ hi k c.rev + t k c.rev < y)

omit h in
/-- The cells met by a clean line. -/
def Sl (lo hi : Cell D → Fin 2 → ℝ) (γ : ℝ) (t : Cell D → P) (c : Fin 2) (y : ℝ) :
    Finset (Cell D) :=
  Finset.univ.filter fun k => lo k c.rev + t k c.rev + γ < y ∧ y < hi k c.rev + t k c.rev - γ

theorem chord_at {c : Fin 2} {y : ℝ} (hy : Clean lo hi γ t c y) (hy0 : 0 < y) (hy1 : y < D c.rev) :
    (∀ k ∈ Sl lo hi γ t c y, lo k c + t k c = ∑ k' ∈ (Sl lo hi γ t c y).filter
      (fun k' => lo k' c + t k' c < lo k c + t k c), (hi k' c - lo k' c)) ∧
    ∑ k ∈ Sl lo hi γ t c y, (hi k c - lo k c) = D c := by
  classical
  have key := chord (Sl lo hi γ t c y) (fun k => lo k c + t k c) (fun k => hi k c - lo k c)
    (L := D c) (Nat.cast_nonneg _) (fun k _ => by linarith [(h.width k c).1, h.err_small,
      h.err_nonneg, h.β0, h.γ0])
    (fun k hk => by
      have := h.bounds k c
      constructor <;> linarith)
    (fun s hs0 hs1 => by
      have hx : pt c s y ∈ ⋃ k, Shift (T k) (t k) := by
        rw [h.cover]
        intro c'
        rcases eq_or_rev c c' with rfl | rfl
        · simp only [pt_self]; exact ⟨hs0, hs1⟩
        · simp only [pt_rev]; exact ⟨hy0.le, hy1.le⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      have b1 := h.mem_box hk c
      have b2 := h.mem_box hk c.rev
      simp only [pt_self, pt_rev] at b1 b2
      refine ⟨k, ?_, b1.1, by linarith [b1.2]⟩
      rcases hy k with hk' | hk'
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩
      · rcases hk' with hk' | hk' <;> linarith [b2.1, b2.2])
    (fun k hk k' hk' hne s h1 h2 h3 h4 => by
      obtain ⟨-, hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨-, hk1', hk2'⟩ := Finset.mem_filter.1 hk'
      have i1 := h.interior_band (k := k) (c := c) (x := pt c s y) (by simpa using h1)
        (by simp; linarith) (by simpa using hk1) (by simpa using hk2)
      have i2 := h.interior_band (k := k') (c := c) (x := pt c s y) (by simpa using h3)
        (by simp; linarith) (by simpa using hk1') (by simpa using hk2')
      exact Set.disjoint_left.1 (h.disj k k' hne) i1 i2)
  exact ⟨fun k hk => key.1 k hk, key.2⟩

/-- Clean heights are dense: an interval longer than the bands contains one. -/
theorem exists_clean (c : Fin 2) {α α' : ℝ} (hlen : 2 * γ * Fintype.card (Cell D) < α' - α) :
    ∃ y, α < y ∧ y < α' ∧ Clean lo hi γ t c y := by
  classical
  set B : Set ℝ := ⋃ k : Cell D, (Icc (lo k c.rev + t k c.rev) (lo k c.rev + t k c.rev + γ) ∪
    Icc (hi k c.rev + t k c.rev - γ) (hi k c.rev + t k c.rev))
  have hB : volume B ≤ ENNReal.ofReal (2 * γ * Fintype.card (Cell D)) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc ∑ k : Cell D, volume (Icc (lo k c.rev + t k c.rev) (lo k c.rev + t k c.rev + γ) ∪
          Icc (hi k c.rev + t k c.rev - γ) (hi k c.rev + t k c.rev))
        ≤ ∑ _k : Cell D, ENNReal.ofReal (2 * γ) := Finset.sum_le_sum fun k _ => by
          refine (measure_union_le _ _).trans ?_
          simp only [Real.volume_Icc]
          rw [← ENNReal.ofReal_add (by linarith [h.γ0]) (by linarith [h.γ0])]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (2 * γ * Fintype.card (Cell D)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (by linarith [h.γ0] : (0 : ℝ) ≤ 2 * γ), ENNReal.ofReal_natCast,
            mul_comm]
  have hnot : ¬ Ioo α α' ⊆ B := by
    intro hsub
    have := (measure_mono (μ := volume) hsub).trans hB
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by have := h.γ0; positivity)] at this
    linarith
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.1 hnot
  refine ⟨y, hy.1, hy.2, fun k => ?_⟩
  simp only [B, mem_iUnion, mem_union, mem_Icc, not_exists, not_or, not_and_or, not_le] at hyB
  obtain ⟨h1, h2⟩ := hyB k
  by_cases hlo : lo k c.rev + t k c.rev + γ < y
  · by_cases hhi : y < hi k c.rev + t k c.rev - γ
    · exact Or.inl ⟨hlo, hhi⟩
    · push Not at hhi
      rcases h2 with h2 | h2
      · linarith
      · exact Or.inr (Or.inr h2)
  · push Not at hlo
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · linarith

omit h in
theorem card_cell : (Fintype.card (Cell D) : ℝ) = (D 0 : ℝ) * D 1 := by
  rw [Fintype.card_pi, Fin.prod_univ_two]
  simp

/-- **Positions.** Every cell sits near an integer position along each axis. -/
theorem exists_pos (k : Cell D) (c : Fin 2) :
    ∃ n : ℕ, n < D c ∧ |lo k c + t k c - n| ≤ err D β := by
  classical
  have hw := h.width k c.rev
  have he := h.err_small
  have he0 := h.err_nonneg
  have hβ := h.β0
  have hγ := h.γ_small
  have hb := h.bounds k c.rev
  set Q := lo k c.rev + t k c.rev
  set Q' := hi k c.rev + t k c.rev
  have hQQ : Q' - Q = hi k c.rev - lo k c.rev := by simp only [Q, Q']; ring
  have hγ0 := h.γ0
  have hγ' : 2 * γ * ((D 0 : ℝ) * D 1) < 1 / 10 := by nlinarith [h.γ0]
  have hlen : 2 * γ * Fintype.card (Cell D) < (Q + 2 * (Q' - Q) / 3) - (Q + (Q' - Q) / 3) := by
    rw [card_cell]; linarith
  obtain ⟨y, hy1, hy2, hcl⟩ := h.exists_clean c hlen
  have hy0 : 0 < y := by linarith
  have hyD : y < D c.rev := by linarith
  obtain ⟨hp, htot⟩ := h.chord_at hcl hy0 hyD
  have hk : k ∈ Sl lo hi γ t c y := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    constructor <;> linarith⟩
  set S := Sl lo hi γ t c y
  set A := S.filter (fun k' => lo k' c + t k' c < lo k c + t k c)
  refine ⟨A.card, ?_, ?_⟩
  · -- the cells of `S` number at most `D c`
    have hcard : (S.card : ℝ) * (1 - 2 * β) ≤ D c := by
      rw [← htot, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k' _ => (h.width k' c).1
    have hA : (A.card : ℝ) * (1 - 2 * β) ≤ lo k c + t k c := by
      rw [hp k hk, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k' _ => (h.width k' c).1
    have hk' := h.bounds k c
    have hwk := h.width k c
    have hS : (A.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le _ _
    have hDc := D_le (D := D) c
    by_contra hge
    push Not at hge
    have : (D c : ℝ) ≤ A.card := by exact_mod_cast hge
    have hβD : 2 * β * (D c : ℝ) ≤ err D β := by
      unfold err; nlinarith
    nlinarith
  · have hsum := hp k hk
    have hdev : |∑ k' ∈ A, (hi k' c - lo k' c) - A.card| ≤ 2 * β * A.card := by
      have e : ∑ k' ∈ A, (hi k' c - lo k' c) - A.card = ∑ k' ∈ A, (hi k' c - lo k' c - 1) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k' ∈ A, |hi k' c - lo k' c - 1| ≤ ∑ _k' ∈ A, 2 * β :=
            Finset.sum_le_sum fun k' _ => abs_le.2 ⟨by linarith [(h.width k' c).1],
              by linarith [(h.width k' c).2]⟩
        _ = 2 * β * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard : (S.card : ℝ) * (1 - 2 * β) ≤ D c := by
      rw [← htot, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k' _ => (h.width k' c).1
    have hS : (A.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_filter_le _ _
    have hDc := D_le (D := D) c
    have hSD : S.card ≤ D c := by
      by_contra hgt
      push Not at hgt
      have hge : (D c : ℝ) + 1 ≤ S.card := by exact_mod_cast hgt
      have hβs := h.β_small
      have h0 : (0 : ℝ) ≤ D c := Nat.cast_nonneg _
      have hβD : 2 * β * ((D c : ℝ) + 1) < 1 / 10 := by nlinarith
      nlinarith
    have hAD : (A.card : ℝ) ≤ (D 0 : ℝ) + D 1 := by
      have : A.card ≤ D c := (Finset.card_filter_le _ _).trans hSD
      have : (A.card : ℝ) ≤ D c := by exact_mod_cast this
      linarith
    rw [hsum]
    refine hdev.trans ?_
    unfold err
    exact mul_le_mul_of_nonneg_left hAD (by linarith)

/-- The position of a cell. -/
def pos (k : Cell D) : Cell D := fun c => ⟨(h.exists_pos k c).choose, (h.exists_pos k c).choose_spec.1⟩

theorem pos_spec (k : Cell D) (c : Fin 2) : |lo k c + t k c - (h.pos k c : ℕ)| ≤ err D β :=
  (h.exists_pos k c).choose_spec.2

theorem pos_injective : Function.Injective h.pos := by
  intro k k' he
  by_contra hne
  have he0 := h.err_nonneg
  have hes := h.err_small
  have hβ := h.β0
  have hγ := h.γ0
  have hc : ∀ c, |(lo k c + t k c) - (lo k' c + t k' c)| ≤ 2 * err D β := fun c => by
    have h1 := h.pos_spec k c
    have h2 := h.pos_spec k' c
    rw [he] at h1
    calc |(lo k c + t k c) - (lo k' c + t k' c)|
        = |(lo k c + t k c - (h.pos k' c : ℕ)) - (lo k' c + t k' c - (h.pos k' c : ℕ))| := by
          ring_nf
      _ ≤ |lo k c + t k c - (h.pos k' c : ℕ)| + |lo k' c + t k' c - (h.pos k' c : ℕ)| :=
          abs_sub _ _
      _ ≤ 2 * err D β := by linarith
  set x : P := fun c => lo k c + t k c + 1 / 2
  have hx : ∀ (j : Cell D), (∀ c, |(lo k c + t k c) - (lo j c + t j c)| ≤ 2 * err D β) →
      x ∈ interior (Shift (T j) (t j)) := by
    intro j hj
    have w0 := h.width j 0
    have w1 := h.width j (Fin.rev 0)
    have a0 := abs_le.1 (hj 0)
    have a1 := abs_le.1 (hj (Fin.rev 0))
    exact h.interior_band (c := 0) (by simp only [x]; linarith) (by simp only [x]; linarith)
      (by simp only [x]; linarith) (by simp only [x]; linarith)
  exact Set.disjoint_left.1 (h.disj k k' hne)
    (hx k fun c => by rw [sub_self, abs_zero]; linarith) (hx k' hc)

theorem pos_bijective : Function.Bijective h.pos :=
  h.pos_injective.bijective_of_finite

/-- The cells met by a half-integer line are those of one position. -/
theorem sl_half (c : Fin 2) (m : Fin (D c.rev)) :
    Clean lo hi γ t c ((m : ℕ) + 1 / 2) ∧
      Sl lo hi γ t c ((m : ℕ) + 1 / 2) = Finset.univ.filter (fun k => h.pos k c.rev = m) := by
  classical
  have he0 := h.err_nonneg
  have hes := h.err_small
  have hβ := h.β0
  have hγ := h.γ0
  have key : ∀ k : Cell D, (h.pos k c.rev = m →
      lo k c.rev + t k c.rev + γ < (m : ℕ) + 1 / 2 ∧ (m : ℕ) + 1 / 2 < hi k c.rev + t k c.rev - γ) ∧
      (h.pos k c.rev ≠ m → ((m : ℕ) + 1 / 2 < lo k c.rev + t k c.rev ∨
        hi k c.rev + t k c.rev < (m : ℕ) + 1 / 2)) := by
    intro k
    have hp := abs_le.1 (h.pos_spec k c.rev)
    have hw := h.width k c.rev
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at hp
      constructor <;> linarith [hp.1, hp.2]
    · have hne : (h.pos k c.rev : ℕ) ≠ m := fun e' => e (Fin.ext e')
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · right
        have : ((h.pos k c.rev : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast hlt
        linarith [hp.1, hp.2]
      · left
        have : ((m : ℕ) : ℝ) + 1 ≤ (h.pos k c.rev : ℕ) := by exact_mod_cast hlt
        linarith [hp.1, hp.2]
  refine ⟨fun k => ?_, ?_⟩
  · by_cases e : h.pos k c.rev = m
    · exact Or.inl ((key k).1 e)
    · exact Or.inr ((key k).2 e)
  · ext k
    simp only [Sl, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_contra e
      rcases (key k).2 e with h1 | h1 <;> linarith [hk.1, hk.2]
    · exact (key k).1

/-- Cells of one original line share the position across it. -/
theorem pos_line (c : Fin 2) {k k' : Cell D} (he : k c.rev = k' c.rev) :
    h.pos k c.rev = h.pos k' c.rev := by
  classical
  set m := h.pos k c.rev
  obtain ⟨hcl, hsl⟩ := h.sl_half c m
  have hm0 : (0 : ℝ) < (m : ℕ) + 1 / 2 := by positivity
  have hm1 : ((m : ℕ) : ℝ) + 1 / 2 < D c.rev := by
    have : (m : ℕ) + 1 ≤ D c.rev := m.2
    have : ((m : ℕ) : ℝ) + 1 ≤ D c.rev := by exact_mod_cast this
    linarith
  have htot := (h.chord_at hcl hm0 hm1).2
  rw [hsl] at htot
  obtain ⟨m₀, hm₀⟩ := h.subset c _ htot
  have hk : k ∈ Finset.univ.filter (fun j => h.pos j c.rev = m) := by simp [m]
  rw [hm₀] at hk
  have hk' : k' ∈ Finset.univ.filter (fun j : Cell D => j c.rev = m₀) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [← he, hk]
  rw [← hm₀] at hk'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
  exact hk'.symm

/-- **Order of the lines.** The first junction lines fix the position across each line. -/
theorem pos_eq (c' : Fin 2) (k : Cell D) : (h.pos k c' : ℕ) = k c' := by
  classical
  have he0 := h.err_nonneg
  have hes := h.err_small
  have hβ := h.β0
  have hrr : c'.rev.rev = c' := Fin.rev_rev c'
  -- the position across lines depends only on the line
  have hdep : ∀ j j' : Cell D, j c' = j' c' → h.pos j c' = h.pos j' c' := by
    intro j j' e
    have := h.pos_line c'.rev (k := j) (k' := j') (by rw [hrr]; exact e)
    rwa [hrr] at this
  have h2 : 2 ≤ D c'.rev := h.two _
  have hD2 : 2 ≤ D c' := h.two _
  have z0 : 0 < D c'.rev := by omega
  have z1 : 1 < D c'.rev := by omega
  -- the position of the line `i`
  let ρ : ℕ → ℕ := fun i => if hi : i < D c' then
    (h.pos (exists_cell c' ⟨i, hi⟩ ⟨0, z0⟩).choose c' : ℕ) else 0
  have hρ : ∀ j : Cell D, (h.pos j c' : ℕ) = ρ (j c') := by
    intro j
    simp only [ρ, dif_pos (j c').2]
    have hspec := (exists_cell c' (D := D) ⟨j c', (j c').2⟩ ⟨0, z0⟩).choose_spec.1
    rw [hdep j (exists_cell c' (D := D) ⟨j c', (j c').2⟩ ⟨0, z0⟩).choose (by rw [hspec])]
  have hstep : ∀ i, i + 1 < D c' → ρ (i + 1) = ρ i + 1 := by
    intro i hi
    obtain ⟨a, ha1, ha2⟩ := exists_cell c' (D := D) ⟨i, by omega⟩ ⟨0, z0⟩
    obtain ⟨b, hb1, hb2⟩ := exists_cell c' (D := D) ⟨i + 1, hi⟩ ⟨1, z1⟩
    have hab := h.mate c' a b (by rw [ha2]) (by rw [hb2]) (by rw [ha1, hb1])
    have pa := abs_le.1 (h.pos_spec a c')
    have pb := abs_le.1 (h.pos_spec b c')
    have la := abs_le.1 (h.near_lo a c')
    have lb := abs_le.1 (h.near_lo b c')
    rw [hρ a, ha1] at pa
    rw [hρ b, hb1] at pb
    rw [ha1] at la
    rw [hb1] at lb
    rw [hab] at pa
    push_cast at lb pb
    have hγ0 := h.γ0
    have h1 : (ρ i : ℝ) < ρ (i + 1) := by
      linarith [pa.1, pa.2, pb.1, pb.2, la.1, la.2, lb.1, lb.2]
    have h2 : (ρ (i + 1) : ℝ) < ρ i + 2 := by
      linarith [pa.1, pa.2, pb.1, pb.2, la.1, la.2, lb.1, lb.2]
    have h1' : ρ i < ρ (i + 1) := by exact_mod_cast h1
    have h2' : ρ (i + 1) < ρ i + 2 := by exact_mod_cast h2
    omega
  have hlin : ∀ i, i < D c' → ρ i = ρ 0 + i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
  have hlast : ρ (D c' - 1) < D c' := by
    obtain ⟨a, ha1, -⟩ := exists_cell c' (D := D) ⟨D c' - 1, by omega⟩ ⟨0, z0⟩
    have := (h.pos a c').2
    rw [hρ a, ha1] at this
    exact this
  rw [hlin _ (by omega)] at hlast
  have hz : ρ 0 = 0 := by omega
  rw [hρ k, hlin _ (k c').2, hz, zero_add]

/-- **Grid rigidity.** No cell moves. -/
theorem rigid : ∀ k, t k = 0 := by
  classical
  have he0 := h.err_nonneg
  have hes := h.err_small
  have hβ := h.β0
  intro k
  funext c
  set m : Fin (D c.rev) := k c.rev
  obtain ⟨hcl, hsl⟩ := h.sl_half c m
  have hm0 : (0 : ℝ) < (m : ℕ) + 1 / 2 := by positivity
  have hm1 : ((m : ℕ) : ℝ) + 1 / 2 < D c.rev := by
    have : (m : ℕ) + 1 ≤ D c.rev := m.2
    have : ((m : ℕ) : ℝ) + 1 ≤ D c.rev := by exact_mod_cast this
    linarith
  have hp := (h.chord_at hcl hm0 hm1).1
  have hS : Sl lo hi γ t c ((m : ℕ) + 1 / 2) =
      Finset.univ.filter (fun j : Cell D => j c.rev = k c.rev) := by
    rw [hsl]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e; exact Fin.ext (by rw [← h.pos_eq c.rev j, e])
    · intro e; exact Fin.ext (by rw [h.pos_eq c.rev j, e])
  have hk : k ∈ Sl lo hi γ t c ((m : ℕ) + 1 / 2) := by rw [hS]; simp
  have e1 := hp k hk
  rw [hS] at e1
  have hfilter : (Finset.univ.filter (fun j : Cell D => j c.rev = k c.rev)).filter
      (fun j => lo j c + t j c < lo k c + t k c) =
      Finset.univ.filter (fun j : Cell D => j c.rev = k c.rev ∧ j c < k c) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have pj := abs_le.1 (h.pos_spec j c)
    have pk := abs_le.1 (h.pos_spec k c)
    rw [h.pos_eq c j] at pj
    rw [h.pos_eq c k] at pk
    have hγ0 := h.γ0
    constructor
    · rintro ⟨e, hlt⟩
      refine ⟨e, ?_⟩
      have : ((j c : ℕ) : ℝ) < (k c : ℕ) + 1 := by linarith [pj.1, pj.2, pk.1, pk.2]
      have : (j c : ℕ) < (k c : ℕ) + 1 := by exact_mod_cast this
      rcases Nat.lt_or_ge (j c : ℕ) (k c : ℕ) with hl | hl
      · exact hl
      · have hjk : (j c : ℕ) = k c := by omega
        exfalso
        have hjk' : j = k := cell_ext c (Fin.ext hjk) e
        rw [hjk'] at hlt
        exact lt_irrefl _ hlt
    · rintro ⟨e, hlt⟩
      refine ⟨e, ?_⟩
      have : (j c : ℕ) + 1 ≤ k c := hlt
      have : ((j c : ℕ) : ℝ) + 1 ≤ (k c : ℕ) := by exact_mod_cast this
      linarith [pj.1, pj.2, pk.1, pk.2]
  rw [hfilter, ← h.line k c] at e1
  simp only [Pi.zero_apply]
  linarith

end GridHyp

end

end Hull.Cham

#print axioms Hull.Cham.GridHyp.rigid
