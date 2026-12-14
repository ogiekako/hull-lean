import Per.RigScan

/-!
# Identifying the cells of a nearly tiled grid

Continue `Per/RigScan`: the translated cells nearly tile the box `[0, D 0] × [0, D 1]`, so every
cell sits near an integer position, bijectively (`Boxy.pos`). Suppose moreover

* (`hmate`) at every junction, a cell and its diagonal neighbour move together up to `ρm`,
* (`hwid`) on a square grid, every cell of the bottom row other than the first is wider by more
  than `4 E` than the cell of the first column at the same distance from the corner.

Then the positions are the template positions (`pos_id`), and every translation is at most `12 E`
(`rigid`). This follows the manuscript (`lem:perlock`, "Recovering the grid positions"): a diagonal
neighbour sits one step up and right (`pos_mate`), so the diagonal chains keep their positions in
order (`pos_diag`); a chain of length `L` fits only on a diagonal of positions of length at least
`L`, so by counting every cell sits at its own position or at its mirror image across the main
diagonal (`pos_or_swap`); a line through the bottom row of positions has widths adding up to
nearly `D 0` (`pos_line_sum`), which excludes mirrored chains. No subset-sum property of the
seams is needed, so the seams may be given with polynomial precision.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem nat_eq_of_near {p m : ℕ} (h1 : (p : ℝ) < m + 1) (h2 : (m : ℝ) - 1 < p) : p = m := by
  have a : p < m + 1 := by exact_mod_cast h1
  have b : (m : ℝ) < p + 1 := by linarith
  have b' : m < p + 1 := by exact_mod_cast b
  omega

namespace Boxy

variable {D : Fin 2 → ℕ} {lo hi : Cell D → Fin 2 → ℝ} {β γ : ℝ} {F : Cell D → Set P}
  (h : Boxy D lo hi β γ F) {T : Cell D → P} {G : Set P} {E : ℝ}
  (hGm : MeasurableSet G) (hE : Err (Tr F T) G ≤ ENNReal.ofReal E) (hE0 : 0 < E)
  (hE1 : E ≤ 1 / 100) (hγc : 2 * γ * Fintype.card (Cell D) ≤ 1 / 30)
  (hβc : 2 * β * Fintype.card (Cell D) ≤ 1 / 30)
  (hG : ∀ c y s, pt c s y ∈ G ↔ (y ∈ Icc 0 (D c.rev : ℝ) ∧ s ∈ Icc 0 (D c : ℝ)))
include h hGm hE hE0 hE1 hγc hβc hG

/-- **A row of positions.** The cells whose position along `c.rev` is `m` have widths along `c`
adding up to within `4 E` of `D c`. -/
theorem pos_line_sum (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4)
    (c : Fin 2) (m : ℕ) (hmD : m + 1 ≤ D c.rev) :
    |∑ k ∈ Finset.univ.filter (fun k : Cell D =>
        (h.pos hGm hE hE0 hE1 hγc hβc hG k c.rev : ℕ) = m), (hi k c - lo k c) - D c| ≤ 4 * E := by
  classical
  have hγ0 := h.γ0
  have hβ0 := h.β0
  have hcard : (0 : ℝ) ≤ Fintype.card (Cell D) := Nat.cast_nonneg _
  obtain ⟨y, hy, hyb, hyK⟩ := h.good_line T hGm hE hE0.le c (a := m + 1 / 3) (b := m + 2 / 3)
    (K := 4 * E) (by linarith) (by nlinarith)
  have hmD' : (m : ℝ) + 1 ≤ D c.rev := by exact_mod_cast hmD
  have hGy : ∀ s, pt c s y ∈ G ↔ s ∈ Icc 0 (D c : ℝ) := by
    intro s
    rw [hG]
    have : y ∈ Icc 0 (D c.rev : ℝ) := ⟨by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith [hy.1], by linarith [hy.2]⟩
    simp [this]
  have hline : ∫⁻ s, ENNReal.ofReal |cnt (lineS lo hi γ T c y) (fun k => lo k c + T k c)
      (fun k => hi k c - lo k c) s - ind1 (Icc 0 (D c : ℝ)) s| ≤ ENNReal.ofReal (4 * E) := by
    refine le_trans (le_of_eq ?_) hyK
    exact lintegral_congr fun s => (h.dev_line T hyb hGy s).symm
  have hs := sum_near hline (Nat.cast_nonneg _) (fun k _ => by linarith [(h.width k c).1, h.β1])
    (by linarith)
  have heq : lineS lo hi γ T c y = Finset.univ.filter (fun k : Cell D =>
      (h.pos hGm hE hE0 hE1 hγc hβc hG k c.rev : ℕ) = m) := by
    ext k₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have e := abs_le.1 (h.pos_spec hGm hE hE0 hE1 hγc hβc hG k₁ c.rev)
    have hw := h.width k₁ c.rev
    constructor
    · intro hk₁
      simp only [lineS, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁
      exact nat_eq_of_near (by linarith [hy.1, hy.2, e.1, e.2, hk₁.1, hk₁.2])
        (by linarith [hy.1, hy.2, e.1, e.2, hk₁.1, hk₁.2])
    · intro hk₁
      rw [hk₁] at e
      simp only [lineS, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> linarith [hy.1, hy.2, e.1, e.2]
  rwa [heq] at hs

/-- **Diagonal neighbours sit diagonally.** -/
theorem pos_mate {ρm : ℝ} {a b : Cell D} (h0 : (b 0 : ℕ) = a 0 + 1) (h1 : (b 1 : ℕ) = a 1 + 1)
    (hT : ∀ c', |T a c' - T b c'| ≤ ρm)
    (hsm : 2 * (12 * E + 2 * β * Fintype.card (Cell D)) + 2 * β + ρm < 1) (c' : Fin 2) :
    (h.pos hGm hE hE0 hE1 hγc hβc hG b c' : ℕ) = h.pos hGm hE hE0 hE1 hγc hβc hG a c' + 1 := by
  have hbc : ((b c' : ℕ) : ℝ) = (a c' : ℕ) + 1 := by
    fin_cases c'
    · show ((b 0 : ℕ) : ℝ) = (a 0 : ℕ) + 1
      exact_mod_cast h0
    · show ((b 1 : ℕ) : ℝ) = (a 1 : ℕ) + 1
      exact_mod_cast h1
  have ea := abs_le.1 (h.pos_spec hGm hE hE0 hE1 hγc hβc hG a c')
  have eb := abs_le.1 (h.pos_spec hGm hE hE0 hE1 hγc hβc hG b c')
  have la := abs_le.1 (h.near_lo a c')
  have lb := abs_le.1 (h.near_lo b c')
  have hTc := abs_le.1 (hT c')
  refine nat_eq_of_near ?_ ?_ <;> push_cast <;> linarith

variable {ρm : ℝ}
  (hmate : ∀ a b : Cell D, (b 0 : ℕ) = a 0 + 1 → (b 1 : ℕ) = a 1 + 1 → ∀ c', |T a c' - T b c'| ≤ ρm)
  (hsm : 2 * (12 * E + 2 * β * Fintype.card (Cell D)) + 2 * β + ρm < 1)

include hmate hsm in
/-- Along a diagonal chain the positions advance diagonally. -/
theorem pos_diag (i : ℕ) : ∀ a b : Cell D, (b 0 : ℕ) = a 0 + i → (b 1 : ℕ) = a 1 + i →
    ∀ c, (h.pos hGm hE hE0 hE1 hγc hβc hG b c : ℕ) = h.pos hGm hE hE0 hE1 hγc hβc hG a c + i := by
  induction i with
  | zero =>
    intro a b h0 h1 c
    have : b = a := cell_ext 0 (Fin.ext h0) (Fin.ext (by
      show (b (Fin.rev 0) : ℕ) = a (Fin.rev 0)
      exact h1))
    rw [this]; rfl
  | succ i ih =>
    intro a b h0 h1 c
    have e0 : (a 0 : ℕ) + i < D 0 := by have := (b 0).isLt; omega
    have e1 : (a 1 : ℕ) + i < D 1 := by have := (b 1).isLt; omega
    set m : Cell D := mk2 ⟨(a 0 : ℕ) + i, e0⟩ ⟨(a 1 : ℕ) + i, e1⟩ with hm
    have hm0 : (m 0 : ℕ) = a 0 + i := rfl
    have hm1 : (m 1 : ℕ) = a 1 + i := rfl
    rw [h.pos_mate hGm hE hE0 hE1 hγc hβc hG (a := m) (b := b) (by omega) (by omega)
      (hmate m b (by omega) (by omega)) hsm c, ih a m hm0 hm1 c]
    ring

variable (hsq : D 0 = D 1)

include hmate hsm hsq in
/-- A position lies in the box spanned by the two coordinates of the cell. -/
theorem pos_box (k : Cell D) (c : Fin 2) :
    min (k 0 : ℕ) (k 1) ≤ (h.pos hGm hE hE0 hE1 hγc hβc hG k c : ℕ) ∧
      (h.pos hGm hE hE0 hE1 hγc hβc hG k c : ℕ) ≤ max (k 0 : ℕ) (k 1) := by
  have hk0 := (k 0).isLt
  have hk1 := (k 1).isLt
  set mn := min (k 0 : ℕ) (k 1) with hmn
  set mx := max (k 0 : ℕ) (k 1) with hmx
  constructor
  · have a0 : (k 0 : ℕ) - mn < D 0 := by omega
    have a1 : (k 1 : ℕ) - mn < D 1 := by omega
    have := h.pos_diag hGm hE hE0 hE1 hγc hβc hG hmate hsm mn
      (mk2 ⟨(k 0 : ℕ) - mn, a0⟩ ⟨(k 1 : ℕ) - mn, a1⟩) k
      (by show (k 0 : ℕ) = (k 0 : ℕ) - mn + mn; omega)
      (by show (k 1 : ℕ) = (k 1 : ℕ) - mn + mn; omega) c
    omega
  · set j := D 0 - 1 - mx with hj
    have b0 : (k 0 : ℕ) + j < D 0 := by omega
    have b1 : (k 1 : ℕ) + j < D 1 := by omega
    have := h.pos_diag hGm hE hE0 hE1 hγc hβc hG hmate hsm j k
      (mk2 ⟨(k 0 : ℕ) + j, b0⟩ ⟨(k 1 : ℕ) + j, b1⟩) rfl rfl c
    have hlt := (h.pos hGm hE hE0 hE1 hγc hβc hG
      (mk2 ⟨(k 0 : ℕ) + j, b0⟩ ⟨(k 1 : ℕ) + j, b1⟩) c).isLt
    have hDc : D c = D 0 := by fin_cases c <;> simp [hsq]
    omega

include hmate hsm hsq in
/-- **A position is the cell or its mirror image.** The cells within a band around the diagonal
fill the same band of positions. -/
theorem pos_or_swap (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4)
    (k : Cell D) :
    ((h.pos hGm hE hE0 hE1 hγc hβc hG k 0 : ℕ) = k 0 ∧
      (h.pos hGm hE hE0 hE1 hγc hβc hG k 1 : ℕ) = k 1) ∨
    ((h.pos hGm hE hE0 hE1 hγc hβc hG k 0 : ℕ) = k 1 ∧
      (h.pos hGm hE hE0 hE1 hγc hβc hG k 1 : ℕ) = k 0) := by
  classical
  have hinj := h.pos_injective hGm hE hE0 hE1 hγc hβc hG hsmall
  have hb := fun k c => h.pos_box hGm hE hE0 hE1 hγc hβc hG hmate hsm hsq k c
  set ps := h.pos hGm hE hE0 hE1 hγc hβc hG with hps
  -- the band of width `m` around the diagonal
  let A : ℕ → Finset (Cell D) := fun m => Finset.univ.filter
    (fun k : Cell D => (k 0 : ℕ) ≤ k 1 + m ∧ (k 1 : ℕ) ≤ k 0 + m)
  have hA : ∀ m, (A m).image ps = A m := by
    intro m
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 hx
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ ⊢
      have := hb k₁ 0; have := hb k₁ 1
      omega
    · rw [Finset.card_image_of_injective _ hinj]
  have hgap : ¬ ((ps k 0 : ℕ) + 1 ≤ ps k 1 + (max (k 0 : ℕ) (k 1) - min (k 0 : ℕ) (k 1)) ∧
      (ps k 1 : ℕ) + 1 ≤ ps k 0 + (max (k 0 : ℕ) (k 1) - min (k 0 : ℕ) (k 1))) := by
    rintro ⟨g1, g2⟩
    set m := max (k 0 : ℕ) (k 1) - min (k 0 : ℕ) (k 1) with hm
    have hm1 : 1 ≤ m := by omega
    have hmem : ps k ∈ A (m - 1) := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← hA (m - 1)] at hmem
    obtain ⟨k', hk', e⟩ := Finset.mem_image.1 hmem
    have := hinj e
    subst this
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    omega
  have := hb k 0; have := hb k 1
  omega

include hmate hsm hsq in
/-- **The positions are the template positions.** Mirror images are excluded by the bottom row: a
mirrored chain would put a cell of the first column, narrower by more than `4 E`, into the bottom
row of positions. -/
theorem pos_id (hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4)
    (hrow : ∑ k ∈ Finset.univ.filter (fun k : Cell D => (k 1 : ℕ) = 0), (hi k 0 - lo k 0) = D 0)
    (hwid : ∀ a b : Cell D, (a 0 : ℕ) = 0 → (b 1 : ℕ) = 0 → (a 1 : ℕ) = b 0 → 1 ≤ (b 0 : ℕ) →
      hi a 0 - lo a 0 + 4 * E < hi b 0 - lo b 0)
    (k : Cell D) (c : Fin 2) : (h.pos hGm hE hE0 hE1 hγc hβc hG k c : ℕ) = k c := by
  classical
  have hinj := h.pos_injective hGm hE hE0 hE1 hγc hβc hG hsmall
  have hsw := fun k => h.pos_or_swap hGm hE hE0 hE1 hγc hβc hG hmate hsm hsq hsmall k
  have hD1 : 1 ≤ D 1 := by have := (k 1).isLt; omega
  have hsum := h.pos_line_sum hGm hE hE0 hE1 hγc hβc hG hsmall 0 0 (by
    show 0 + 1 ≤ D 1; omega)
  have hbij := h.pos_bijective hGm hE hE0 hE1 hγc hβc hG hsmall
  have hdiag := h.pos_diag hGm hE hE0 hE1 hγc hβc hG hmate hsm
  set ps := h.pos hGm hE hE0 hE1 hγc hβc hG with hps
  -- the bottom row of positions
  set R0 := Finset.univ.filter (fun k : Cell D => (ps k 1 : ℕ) = 0) with hR0
  set B0 := Finset.univ.filter (fun k : Cell D => (k 1 : ℕ) = 0) with hB0
  change |∑ k ∈ R0, (hi k 0 - lo k 0) - D 0| ≤ 4 * E at hsum
  -- `ps` maps `R0` onto `B0`
  have hmap : ∀ k ∈ R0, ps k ∈ B0 := by
    intro k hk
    simp only [hR0, hB0, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk
  have hsurj : ∀ b ∈ B0, ∃ k ∈ R0, ps k = b := by
    intro b hb
    obtain ⟨k, rfl⟩ := hbij.2 b
    refine ⟨k, ?_, rfl⟩
    simp only [hR0, hB0, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb
  have hB : ∑ b ∈ B0, (hi b 0 - lo b 0) = ∑ k ∈ R0, (hi (ps k) 0 - lo (ps k) 0) := by
    refine (Finset.sum_nbij ps hmap (fun a _ b _ e => hinj e) ?_ (fun _ _ => rfl)).symm
    intro b hb
    obtain ⟨k, hk, e⟩ := hsurj b hb
    exact ⟨k, hk, e⟩
  -- no cell of the bottom row of positions is mirrored
  have hfix : ∀ k ∈ R0, ps k = k := by
    by_contra hc
    push Not at hc
    obtain ⟨k₀, hk₀, hne⟩ := hc
    have hle : ∀ k ∈ R0, hi k 0 - lo k 0 ≤ hi (ps k) 0 - lo (ps k) 0 := by
      intro k hk
      by_cases e : ps k = k
      · rw [e]
      · simp only [hR0, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hsw k with ⟨a0, a1⟩ | ⟨a0, a1⟩
        · exact absurd (cell_ext 0 (Fin.ext a0) (Fin.ext a1)) e
        · have hk1 : 1 ≤ (k 1 : ℕ) := by
            by_contra h0
            exact e (cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
              show (ps k 1 : ℕ) = k 1; omega)))
          have := hwid k (ps k) (by omega) hk (by omega) (by omega)
          linarith
    have hlt : hi k₀ 0 - lo k₀ 0 + 4 * E < hi (ps k₀) 0 - lo (ps k₀) 0 := by
      simp only [hR0, Finset.mem_filter, Finset.mem_univ, true_and] at hk₀
      rcases hsw k₀ with ⟨a0, a1⟩ | ⟨a0, a1⟩
      · exact absurd (cell_ext 0 (Fin.ext a0) (Fin.ext a1)) hne
      · have hk1 : 1 ≤ (k₀ 1 : ℕ) := by
          by_contra h0
          exact hne (cell_ext 0 (Fin.ext (by omega)) (Fin.ext (by
            show (ps k₀ 1 : ℕ) = k₀ 1; omega)))
        exact hwid k₀ (ps k₀) (by omega) hk₀ (by omega) (by omega)
    have hsplit : ∑ k ∈ R0, (hi k 0 - lo k 0) + 4 * E <
        ∑ k ∈ R0, (hi (ps k) 0 - lo (ps k) 0) := by
      have h2 := Finset.single_le_sum (f := fun k => (hi (ps k) 0 - lo (ps k) 0) -
        (hi k 0 - lo k 0)) (fun k hk => by linarith [hle k hk]) hk₀
      rw [Finset.sum_sub_distrib] at h2
      linarith
    rw [← hB, hrow] at hsplit
    have := abs_le.1 hsum
    linarith
  -- the bottom row stays, hence every chain below the diagonal stays
  have hbot : ∀ b ∈ B0, ps b = b := by
    intro b hb
    obtain ⟨k, hk, e⟩ := hsurj b hb
    rw [← e, hfix k hk, hfix k hk]
  have hbelow : ∀ k : Cell D, (k 1 : ℕ) ≤ k 0 → ps k = k := by
    intro k hk
    have a0 : (k 0 : ℕ) - k 1 < D 0 := by omega
    set b : Cell D := mk2 ⟨(k 0 : ℕ) - k 1, a0⟩ ⟨0, by omega⟩ with hbd
    have hbB : b ∈ B0 := by
      simp only [hB0, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hd := hdiag (k 1) b k
      (by show (k 0 : ℕ) = (k 0 : ℕ) - k 1 + k 1; omega) (by show (k 1 : ℕ) = 0 + k 1; omega)
    have hb := hbot b hbB
    funext c
    apply Fin.ext
    rw [hd c, hb]
    fin_cases c
    · show (k 0 : ℕ) - k 1 + k 1 = k 0; omega
    · show 0 + (k 1 : ℕ) = k 1; omega
  by_cases hk : (k 1 : ℕ) ≤ k 0
  · rw [hbelow k hk]
  · rcases hsw k with ⟨a0, a1⟩ | ⟨a0, a1⟩
    · fin_cases c
      · exact a0
      · exact a1
    · exfalso
      have e : ps (ps k) = ps k := hbelow (ps k) (by omega)
      have := hinj e
      have : (ps k 0 : ℕ) = k 0 := by rw [this]
      omega

include hmate hsm hsq in
/-- **Rigidity of the grid.** Every translation is at most `12 E`. -/
theorem rigid
    (hρ : 2 * (12 * E + 2 * β * Fintype.card (Cell D)) + γ + 2 * β < 1 / 3)
    (hline : ∀ k c, lo k c = ∑ k' ∈ Finset.univ.filter
      (fun k' : Cell D => k' c.rev = k c.rev ∧ k' c < k c), (hi k' c - lo k' c))
    (hrow : ∑ k ∈ Finset.univ.filter (fun k : Cell D => (k 1 : ℕ) = 0), (hi k 0 - lo k 0) = D 0)
    (hwid : ∀ a b : Cell D, (a 0 : ℕ) = 0 → (b 1 : ℕ) = 0 → (a 1 : ℕ) = b 0 → 1 ≤ (b 0 : ℕ) →
      hi a 0 - lo a 0 + 4 * E < hi b 0 - lo b 0)
    (k : Cell D) (c : Fin 2) : |T k c| ≤ 12 * E := by
  have hcard : (0 : ℝ) ≤ Fintype.card (Cell D) := Nat.cast_nonneg _
  have hβ0 := h.β0
  have hγ0 := h.γ0
  have hc1 : (1 : ℝ) ≤ Fintype.card (Cell D) := by
    have : 0 < Fintype.card (Cell D) := Fintype.card_pos_iff.2 ⟨k⟩
    exact_mod_cast this
  have hsmall : 12 * E + 2 * β * Fintype.card (Cell D) + γ + 2 * β ≤ 1 / 4 := by
    nlinarith
  refine h.exact hGm hE hE0 hE1 hγc hG (ρ := 12 * E + 2 * β * Fintype.card (Cell D))
    (fun k c => ?_) hρ hline k c
  have := h.pos_spec hGm hE hE0 hE1 hγc hβc hG k c
  rwa [h.pos_id hGm hE hE0 hE1 hγc hβc hG hmate hsm hsq hsmall hrow hwid k c] at this

end Boxy

end

end Hull.Per
