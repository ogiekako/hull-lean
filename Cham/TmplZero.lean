import Cham.TmplPieces

/-!
# The zero tiling

The pieces of the template, unmoved, have disjoint interiors and fill `B₀`. Every piece other than
the base and the walls lies in the full cells listed by `cells`; pieces with no common full cell
are separated by the tiling of the grid rectangle, and a cell is separated from an anchor or a top
triangle cut from it by the line of the cut.
-/

namespace Hull.Cham

open Set Matrix

noncomputable section

namespace Tmpl

variable {τ : Tmpl} {β γ : ℝ}

/-- The full cells a piece lies in (none for the base and the walls). -/
def cells : Pc τ → Finset (ℕ × ℕ)
  | .base | .wl | .wr => ∅
  | .cell k => {((k 0 : ℕ), (k 1 : ℕ))}
  | .ancL i => {(0, τ.ar i - 1), (0, τ.ar i)}
  | .ancR i => {(τ.W - 1, τ.ar i - 1), (τ.W - 1, τ.ar i)}
  | .top j => {(τ.tc j - 1, τ.H - 1), (τ.tc j, τ.H - 1)}

/-- The pieces other than the base and the walls. -/
def NF : Pc τ → Prop
  | .base | .wl | .wr => False
  | _ => True

/-- The grid rectangle. -/
def R (τ : Tmpl) : Set P := {y | 0 ≤ y 0 ∧ y 0 ≤ τ.W ∧ 0 ≤ y 1 ∧ y 1 ≤ τ.H}

theorem L0_cell (k : Cell τ.D) : τ.L0 (.cell k) = τ.cell (k 0) (k 1) := rfl

theorem ne_zero_of_fst {a b : ℝ} (ha : a ≠ 0) : (![a, b] : P) ≠ 0 := fun e => ha (by
  simpa using congrFun e 0)

theorem ne_zero_of_snd {a b : ℝ} (hb : b ≠ 0) : (![a, b] : P) ≠ 0 := fun e => hb (by
  simpa using congrFun e 1)

namespace OK

variable (h : τ.OK β γ)
include h

theorem sub_cells : ∀ k : Pc τ, NF k → HSet (τ.L0 k) ⊆ ⋃ p ∈ cells k, HSet (τ.full p.1 p.2)
  | .cell k, _ => fun y hy => by
    simp only [cells, Finset.mem_singleton, iUnion_iUnion_eq_left]
    exact cell_sub_full hy
  | .ancL i, _ => fun y hy => by
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    exact h.ancL_sub i hy
  | .ancR i, _ => fun y hy => by
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    exact h.ancR_sub i hy
  | .top j, _ => fun y hy => by
    simp only [cells, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left]
    exact h.top_sub j hy

theorem cells_lt : ∀ k : Pc τ, ∀ p ∈ cells k, p.1 < τ.W ∧ p.2 < τ.H := by
  have hW := h.W2
  have hH := h.H3
  intro k p hp
  cases k with
  | base | wl | wr => simp [cells] at hp
  | cell k =>
    simp only [cells, Finset.mem_singleton] at hp
    subst hp
    exact cell_lt k
  | ancL i =>
    have := h.ar_le i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> constructor <;> simp <;> omega
  | ancR i =>
    have := h.ar_le i
    simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> constructor <;> simp <;> omega
  | top j =>
    have := h.tc_lt j
    simp only [cells, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> constructor <;> simp <;> omega

theorem sub_R {k : Pc τ} (hk : NF k) : HSet (τ.L0 k) ⊆ τ.R := by
  intro y hy
  obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (h.sub_cells k hk hy)
  obtain ⟨hs, hr⟩ := h.cells_lt k p hp
  exact h.full_sub_R hs hr hy

theorem disj_of_cells {k k' : Pc τ} (hk : NF k) (hk' : NF k')
    (hd : Disjoint (cells k) (cells k')) :
    Disjoint (interior (HSet (τ.L0 k))) (interior (HSet (τ.L0 k'))) := by
  refine Disjoint.mono (interior_mono (h.sub_cells k hk)) (interior_mono (h.sub_cells k' hk'))
    (disjoint_interior_biUnion _ _ _ _ (fun _ => isClosed_hSet _) (fun _ => isClosed_hSet _)
      fun p hp p' hp' => ?_)
  obtain ⟨hs, hr⟩ := h.cells_lt k p hp
  obtain ⟨hs', hr'⟩ := h.cells_lt k' p' hp'
  refine h.disj_full hs hr hs' hr' fun e => ?_
  exact Finset.disjoint_left.1 hd hp (by rw [show p = p' from e]; exact hp')

/-! ## Pairs of pieces -/

theorem disj_cell_ancL (k : Cell τ.D) (i : Fin τ.nA) :
    Disjoint (interior (HSet (τ.L0 (.cell k)))) (interior (HSet (τ.L0 (.ancL i)))) := by
  have ha := h.aL_pos i
  by_cases e1 : (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) = τ.ar i
  · refine (disj_of_sep (n := ![1, τ.aL i]) (c := τ.aL i * (τ.Y (τ.ar i) 0 + 1 / 5))
      (ne_zero_of_fst one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)).symm
    · rw [L0, mem_ancL] at hy; rw [dot_vec]; linarith [hy.2.2]
    · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e1.1, e1.2]; exact cutLup_mem) hy
      simp only [cutLup, dot_vec] at this
      rw [dot_vec]; linarith
  by_cases e2 : (k 0 : ℕ) = 0 ∧ (k 1 : ℕ) = τ.ar i - 1
  · refine (disj_of_sep (n := ![1, -τ.aL i]) (c := -(τ.aL i * (τ.Y (τ.ar i) 0 - 1 / 5)))
      (ne_zero_of_fst one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)).symm
    · rw [L0, mem_ancL] at hy; rw [dot_vec]; linarith [hy.2.1]
    · have hmem := cutLlo_mem (τ := τ) (i := i)
      rcases hmem with hmem | hmem
      · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e2.1, e2.2]; exact hmem) hy
        simp only [cutLlo, dot_vec] at this
        rw [dot_vec]; linarith
      · exact absurd hmem (by have := h.ar_ge i; omega)
  refine h.disj_of_cells trivial trivial ?_
  simp only [cells, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, not_or]
  exact ⟨fun e => e2 e, fun e => e1 e⟩

theorem disj_cell_ancR (k : Cell τ.D) (i : Fin τ.nA) :
    Disjoint (interior (HSet (τ.L0 (.cell k)))) (interior (HSet (τ.L0 (.ancR i)))) := by
  have ha := h.aR_pos i
  have hW := h.W2
  by_cases e1 : (k 0 : ℕ) = τ.W - 1 ∧ (k 1 : ℕ) = τ.ar i
  · refine disj_of_sep (n := ![1, -τ.aR i]) (c := τ.W - τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) + 1 / 5))
      (ne_zero_of_fst one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)
    · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e1.1, e1.2]; exact cutRup_mem (by omega)) hy
      simp only [cutRup, dot_vec] at this
      rw [dot_vec]; linarith
    · rw [L0, mem_ancR] at hy; rw [dot_vec]; linarith [hy.2.2]
  by_cases e2 : (k 0 : ℕ) = τ.W - 1 ∧ (k 1 : ℕ) = τ.ar i - 1
  · refine disj_of_sep (n := ![1, τ.aR i]) (c := τ.W + τ.aR i * (τ.Y (τ.ar i) (τ.W - 1) - 1 / 5))
      (ne_zero_of_fst one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)
    · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e2.1, e2.2]; exact cutRlo_mem (by omega) (h.ar_ge i)) hy
      simp only [cutRlo, dot_vec] at this
      rw [dot_vec]; linarith
    · rw [L0, mem_ancR] at hy; rw [dot_vec]; linarith [hy.2.1]
  refine h.disj_of_cells trivial trivial ?_
  simp only [cells, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, not_or]
  exact ⟨fun e => e2 e, fun e => e1 e⟩

theorem disj_cell_top (k : Cell τ.D) (j : Fin τ.nT) :
    Disjoint (interior (HSet (τ.L0 (.cell k)))) (interior (HSet (τ.L0 (.top j)))) := by
  have hg := h.g_gt j
  have hH := h.H3
  by_cases e1 : (k 0 : ℕ) = τ.tc j - 1 ∧ (k 1 : ℕ) = τ.H - 1
  · refine disj_of_sep (n := ![τ.g j, 1]) (c := τ.g j * τ.X (τ.H - 1) (τ.tc j) + τ.H - 1 / 5)
      (ne_zero_of_snd one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)
    · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e1.1, e1.2]; exact cutTl_mem (by omega) (h.tc_ge j)) hy
      simp only [cutTl, dot_vec] at this
      rw [dot_vec]; linarith
    · rw [L0, mem_top] at hy; rw [dot_vec]; linarith [hy.2.1]
  by_cases e2 : (k 0 : ℕ) = τ.tc j ∧ (k 1 : ℕ) = τ.H - 1
  · refine disj_of_sep (n := ![-τ.g j, 1]) (c := -(τ.g j * τ.X (τ.H - 1) (τ.tc j)) + τ.H - 1 / 5)
      (ne_zero_of_snd one_ne_zero) (fun y hy => ?_) (fun y hy => ?_)
    · have := le_of_mem_hSet (L := τ.cell (k 0) (k 1)) (by rw [e2.1, e2.2]; exact cutTr_mem (by omega)) hy
      simp only [cutTr, dot_vec] at this
      rw [dot_vec]; linarith
    · rw [L0, mem_top] at hy; rw [dot_vec]; linarith [hy.2.2]
  refine h.disj_of_cells trivial trivial ?_
  simp only [cells, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, not_or]
  exact ⟨fun e => e1 e, fun e => e2 e⟩

theorem disj_nonframe : ∀ k k' : Pc τ, NF k → NF k' → k ≠ k' →
    Disjoint (interior (HSet (τ.L0 k))) (interior (HSet (τ.L0 k'))) := by
  have hW := h.W2
  have hH := h.H3
  intro k k' hk hk' hne
  cases k with
  | base | wl | wr => exact hk.elim
  | cell a =>
    cases k' with
    | base | wl | wr => exact hk'.elim
    | cell b =>
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_singleton_left, Finset.mem_singleton, Prod.mk.injEq]
      intro e
      exact hne (congrArg Pc.cell (cell_ext 0 (Fin.ext e.1) (Fin.ext e.2)))
    | ancL i => exact h.disj_cell_ancL a i
    | ancR i => exact h.disj_cell_ancR a i
    | top j => exact h.disj_cell_top a j
  | ancL i =>
    cases k' with
    | base | wl | wr => exact hk'.elim
    | cell b => exact (h.disj_cell_ancL b i).symm
    | ancL i' =>
      have hii : i ≠ i' := fun e => hne (by rw [e])
      have := h.ar_sep i i' hii
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | ancR i' =>
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | top j =>
      have := h.ar_le i
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
  | ancR i =>
    cases k' with
    | base | wl | wr => exact hk'.elim
    | cell b => exact (h.disj_cell_ancR b i).symm
    | ancL i' =>
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | ancR i' =>
      have hii : i ≠ i' := fun e => hne (by rw [e])
      have := h.ar_sep i i' hii
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | top j =>
      have := h.ar_le i
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
  | top j =>
    cases k' with
    | base | wl | wr => exact hk'.elim
    | cell b => exact (h.disj_cell_top b j).symm
    | ancL i =>
      have := h.ar_le i
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | ancR i =>
      have := h.ar_le i
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega
    | top j' =>
      have hjj : j ≠ j' := fun e => hne (by rw [e])
      have := h.tc_sep j j' hjj
      have := h.tc_ge j
      have := h.tc_ge j'
      refine h.disj_of_cells trivial trivial ?_
      simp only [cells, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      omega

/-! ## The frame pieces -/

theorem disj_base {k : Pc τ} (hk : k ≠ .base) :
    Disjoint (interior (HSet (τ.L0 .base))) (interior (HSet (τ.L0 k))) := by
  refine disj_of_sep (n := ![0, 1]) (c := 0) (ne_zero_of_snd one_ne_zero) (fun y hy => ?_)
    (fun y hy => ?_)
  · rw [L0, mem_base] at hy; rw [dot_vec]; linarith [hy.2.2.1]
  · rw [dot_vec]
    cases k with
    | base => exact absurd rfl hk
    | wl => rw [L0, mem_wallL] at hy; linarith [hy.2.2.1]
    | wr => rw [L0, mem_wallR] at hy; linarith [hy.2.2.1]
    | cell a => linarith [(h.sub_R (k := .cell a) trivial hy).2.2.1]
    | ancL i => linarith [(h.sub_R (k := .ancL i) trivial hy).2.2.1]
    | ancR i => linarith [(h.sub_R (k := .ancR i) trivial hy).2.2.1]
    | top j => linarith [(h.sub_R (k := .top j) trivial hy).2.2.1]

theorem disj_wl {k : Pc τ} (hk : k ≠ .base) (hk' : k ≠ .wl) :
    Disjoint (interior (HSet (τ.L0 .wl))) (interior (HSet (τ.L0 k))) := by
  have hW : (0 : ℝ) ≤ τ.W := by positivity
  refine disj_of_sep (n := ![1, 0]) (c := 0) (ne_zero_of_fst one_ne_zero) (fun y hy => ?_)
    (fun y hy => ?_)
  · rw [L0, mem_wallL] at hy; rw [dot_vec]; linarith [hy.2.1]
  · rw [dot_vec]
    cases k with
    | base => exact absurd rfl hk
    | wl => exact absurd rfl hk'
    | wr => rw [L0, mem_wallR] at hy; linarith [hy.2.1]
    | cell a => linarith [(h.sub_R (k := .cell a) trivial hy).1]
    | ancL i => linarith [(h.sub_R (k := .ancL i) trivial hy).1]
    | ancR i => linarith [(h.sub_R (k := .ancR i) trivial hy).1]
    | top j => linarith [(h.sub_R (k := .top j) trivial hy).1]

theorem disj_wr {k : Pc τ} (hk : NF k) :
    Disjoint (interior (HSet (τ.L0 k))) (interior (HSet (τ.L0 .wr))) := by
  refine disj_of_sep (n := ![1, 0]) (c := τ.W) (ne_zero_of_fst one_ne_zero) (fun y hy => ?_)
    (fun y hy => ?_)
  · rw [dot_vec]; linarith [(h.sub_R hk hy).2.1]
  · rw [L0, mem_wallR] at hy; rw [dot_vec]; linarith [hy.2.1]

/-- **The pieces of the zero tiling have disjoint interiors.** -/
theorem disj_zero : Disj τ.L0 := by
  have key : ∀ k k' : Pc τ, k ≠ k' → (k = .base ∨ k = .wl ∨ k = .wr) →
      Disjoint (interior (HSet (τ.L0 k))) (interior (HSet (τ.L0 k'))) := by
    intro k k' hne hk
    rcases hk with rfl | rfl | rfl
    · exact h.disj_base hne.symm
    · by_cases hb : k' = .base
      · subst hb; exact (h.disj_base (by simp)).symm
      · exact h.disj_wl hb hne.symm
    · cases k' with
      | base => exact (h.disj_base (by simp)).symm
      | wl => exact (h.disj_wl (by simp) (by simp)).symm
      | wr => exact absurd rfl hne
      | cell a => exact (h.disj_wr (k := .cell a) trivial).symm
      | ancL i => exact (h.disj_wr (k := .ancL i) trivial).symm
      | ancR i => exact (h.disj_wr (k := .ancR i) trivial).symm
      | top j => exact (h.disj_wr (k := .top j) trivial).symm
  intro k k' hne
  have nf : ∀ k : Pc τ, ¬(k = .base ∨ k = .wl ∨ k = .wr) → NF k := by
    intro k hk
    cases k with
    | base | wl | wr => simp at hk
    | _ => trivial
  by_cases hk : k = .base ∨ k = .wl ∨ k = .wr
  · exact key k k' hne hk
  by_cases hk' : k' = .base ∨ k' = .wl ∨ k' = .wr
  · exact (key k' k hne.symm hk').symm
  exact h.disj_nonframe k k' (nf k hk) (nf k' hk') hne

/-! ## The union -/

theorem R_sub_B0 : τ.R ⊆ HSet (B0Rep τ.W τ.H τ.T) := by
  intro y hy
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hT := h.T0
  rw [mem_B0]
  refine ⟨by linarith, by linarith, h4, by linarith, by linarith, by linarith, by linarith⟩

theorem sub_B0 (k : Pc τ) : HSet (τ.L0 k) ⊆ HSet (B0Rep τ.W τ.H τ.T) := by
  have hT := h.T0
  have hW : (0 : ℝ) ≤ τ.W := by positivity
  cases k with
  | base => exact base_subset_B0 (by have := h.H3; exact_mod_cast (by omega : 1 ≤ τ.H))
  | wl =>
    intro y hy
    rw [L0, mem_wallL] at hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    rw [mem_B0]
    refine ⟨h1, by linarith, by linarith, h4, by linarith, by linarith, by linarith⟩
  | wr =>
    intro y hy
    rw [L0, mem_wallR] at hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    rw [mem_B0]
    refine ⟨by linarith, h1, by linarith, by linarith, h4, by linarith, by linarith⟩
  | cell a => exact (h.sub_R (k := .cell a) trivial).trans h.R_sub_B0
  | ancL i => exact (h.sub_R (k := .ancL i) trivial).trans h.R_sub_B0
  | ancR i => exact (h.sub_R (k := .ancR i) trivial).trans h.R_sub_B0
  | top j => exact (h.sub_R (k := .top j) trivial).trans h.R_sub_B0

theorem R_sub_union {y : P} (hy : y ∈ τ.R) : ∃ k : Pc τ, NF k ∧ y ∈ HSet (τ.L0 k) := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  obtain ⟨s, hs, r, hr, hmem⟩ := h.cover_rect h1 h2 h3 h4
  rw [vec2_eq] at hmem
  rcases h.full_sub hmem with hc | ⟨i, hi, -⟩ | ⟨i, hi, -⟩ | ⟨j, hj, -⟩
  · exact ⟨.cell (mk2 (D := τ.D) ⟨s, hs⟩ ⟨r, hr⟩), trivial, hc⟩
  · exact ⟨.ancL i, trivial, hi⟩
  · exact ⟨.ancR i, trivial, hi⟩
  · exact ⟨.top j, trivial, hj⟩

/-- **The pieces of the zero tiling fill `B₀`.** -/
theorem union_zero : Union τ.L0 = HSet (B0Rep τ.W τ.H τ.T) := by
  apply Subset.antisymm
  · exact iUnion_subset h.sub_B0
  intro y hy
  rw [mem_B0] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hy
  refine mem_iUnion.2 ?_
  by_cases hy1 : y 1 ≤ 0
  · exact ⟨.base, by rw [L0, mem_base]; exact ⟨h1, h2, hy1, h6, h7⟩⟩
  push Not at hy1
  by_cases hx0 : y 0 ≤ 0
  · exact ⟨.wl, by rw [L0, mem_wallL]; exact ⟨h1, hx0, hy1.le, h4⟩⟩
  push Not at hx0
  by_cases hxW : (τ.W : ℝ) ≤ y 0
  · exact ⟨.wr, by rw [L0, mem_wallR]; exact ⟨h2, hxW, hy1.le, h5⟩⟩
  push Not at hxW
  obtain ⟨k, -, hk⟩ := h.R_sub_union ⟨hx0.le, hxW.le, hy1.le, h3⟩
  exact ⟨k, hk⟩

end OK

end Tmpl

end

end Hull.Cham
