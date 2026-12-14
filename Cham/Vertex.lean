import Cham.Atom
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# A positive minimum over a bounded polyhedron is at least `1 / (d! M ^ d)`

The minimum of a coordinate over a nonempty bounded polyhedron `∑ a i * y i + c ≤ 0`
(integer `a`, `c`, `|a i| ≤ M`) is attained at a point where `d` rows with linearly independent
coefficients are tight (`exists_vertex`). By Cramer's rule the minimum is an integer divided by a
nonzero integer determinant, hence at least `1 / (d! M ^ d)` when positive (`min_bound`).
The same bound holds on a closed bounded set given by clauses of atoms (`cnf_bound`).
-/

namespace Hull.Cham

open Matrix Module

namespace Atom

variable {d : ℕ}

/-- The coefficient vector of an atom. -/
def vec (l : Atom d) : Fin d → ℝ := fun i => (l.a i : ℝ)

theorem val_eq (l : Atom d) (y : Fin d → ℝ) : l.val y = l.vec ⬝ᵥ y + l.c := by
  simp [val, vec, dotProduct]

theorem val_add_smul (l : Atom d) (y u : Fin d → ℝ) (s : ℝ) :
    l.val (y + s • u) = l.val y + s * (l.vec ⬝ᵥ u) := by
  rw [val_eq, val_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

end Atom

/-- The points satisfying all atoms of `L` weakly. -/
def Feas {d : ℕ} (L : List (Atom d)) (y : Fin d → ℝ) : Prop := ∀ l ∈ L, l.val y ≤ 0

variable {d : ℕ}

theorem isClosed_feas (L : List (Atom d)) : IsClosed {y | Feas L y} := by
  have : {y | Feas L y} = ⋂ l ∈ L, {y | l.val y ≤ 0} := by ext; simp [Feas]
  rw [this]
  refine isClosed_biInter fun l _ => isClosed_le ?_ continuous_const
  show Continuous fun y : Fin d → ℝ => ∑ i, (l.a i : ℝ) * y i + l.c
  fun_prop

/-- A linear functional on `Fin d → ℝ` is a dot product. -/
theorem functional_eq (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (w : Fin d → ℝ) :
    f w = w ⬝ᵥ fun i => f (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp only [dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

/-- Moving along a direction keeps the atoms with slack for small steps. -/
theorem eventually_feas (L : List (Atom d)) (y w : Fin d → ℝ) (hy : Feas L y)
    (hw : ∀ l ∈ L, l.val y = 0 → l.vec ⬝ᵥ w = 0) :
    ∃ s : ℝ, 0 < s ∧ Feas L (y + s • w) := by
  have hev : ∀ l ∈ L, ∀ᶠ s in nhds (0 : ℝ), l.val (y + s • w) ≤ 0 := by
    intro l hl
    rcases (hy l hl).lt_or_eq with hlt | heq
    · have hc : Continuous fun s : ℝ => l.val (y + s • w) := by
        simp only [Atom.val_add_smul]; fun_prop
      have := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds (by simpa using hlt))
      exact this.mono fun _ h => h.le
    · exact Filter.Eventually.of_forall fun s => by
        rw [Atom.val_add_smul, hw l hl heq, heq]; simp
  have hall : ∀ᶠ s in nhds (0 : ℝ), ∀ l ∈ L, l.val (y + s • w) ≤ 0 := by
    have := (Filter.eventually_all_finite (List.finite_toSet L)).2 (fun l (hl : l ∈ L) => hev l hl)
    exact this
  obtain ⟨s, hs, hpos⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  exact ⟨s, hpos, hs⟩

/-- Tight rows can be completed to `d` tight rows with independent coefficients at a minimizer. -/
theorem vertex_aux (L : List (Atom d)) (R : ℝ) (hb : ∀ y, Feas L y → ∀ i, |y i| ≤ R)
    (j₀ : Fin d) :
    ∀ m k, d - k = m → k ≤ d → ∀ (y : Fin d → ℝ) (rows : Fin k → Atom d),
      Feas L y → (∀ z, Feas L z → y j₀ ≤ z j₀) →
      (∀ j, rows j ∈ L ∧ (rows j).val y = 0) → LinearIndependent ℝ (fun j => (rows j).vec) →
      ∃ (y' : Fin d → ℝ) (rows' : Fin d → Atom d), Feas L y' ∧ y' j₀ = y j₀ ∧
        (∀ j, rows' j ∈ L ∧ (rows' j).val y' = 0) ∧
          LinearIndependent ℝ (fun j => (rows' j).vec) := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk hkd y rows hy _ hr hli
    obtain rfl : k = d := by omega
    exact ⟨y, rows, hy, rfl, hr, hli⟩
  | succ m ih =>
    intro k hk hkd y rows hy hmin hr hli
    set V := Submodule.span ℝ (Set.range fun j => (rows j).vec)
    by_cases hA : ∃ l ∈ L, l.val y = 0 ∧ l.vec ∉ V
    · obtain ⟨l, hl, hl0, hlV⟩ := hA
      refine ih (k + 1) (by omega) (by omega) y (Fin.snoc (α := fun _ => Atom d) rows l) hy hmin
        (fun j => ?_) ?_
      · induction j using Fin.lastCases with
        | last => simpa using ⟨hl, hl0⟩
        | cast j => simpa using hr j
      · have : (fun j => (Fin.snoc (α := fun _ => Atom d) rows l j).vec) =
            Fin.snoc (fun j => (rows j).vec) l.vec := by
          ext j : 1
          induction j using Fin.lastCases <;> simp
        rw [this]
        exact hli.finSnoc hlV
    push Not at hA
    have hVtop : V < ⊤ := by
      refine lt_top_iff_ne_top.2 fun h => ?_
      have h1 : finrank ℝ V ≤ k := by
        simpa [Set.finrank, V] using finrank_range_le_card (R := ℝ) (fun j => (rows j).vec)
      rw [h, finrank_top, Module.finrank_fin_fun] at h1
      omega
    obtain ⟨f, hf0, hVf⟩ := V.exists_le_ker_of_lt_top hVtop
    set u : Fin d → ℝ := fun i => f (Pi.single i 1)
    have hfu : ∀ w, f w = w ⬝ᵥ u := functional_eq f
    have hVu : ∀ w ∈ V, w ⬝ᵥ u = 0 := fun w hw => by rw [← hfu]; exact hVf hw
    have htight : ∀ l ∈ L, l.val y = 0 → l.vec ⬝ᵥ u = 0 := fun l hl h0 => hVu _ (hA l hl h0)
    -- the objective does not change along `u`
    have hu0 : u j₀ = 0 := by
      by_contra hne
      obtain ⟨s, hs, hfs⟩ := eventually_feas L y (-(u j₀) • u) hy (fun l hl h0 => by
        rw [dotProduct_smul, htight l hl h0, smul_zero])
      have h1 := hmin _ hfs
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : 0 < s * (u j₀ * u j₀) := mul_pos hs (mul_self_pos.2 hne)
      nlinarith
    -- some atom moves along `u`, by boundedness
    have hmove : ∃ l ∈ L, l.vec ⬝ᵥ u ≠ 0 := by
      by_contra hno
      push Not at hno
      have hu : u ≠ 0 := by
        intro hu
        apply hf0
        exact LinearMap.ext fun w => by rw [hfu, hu, dotProduct_zero]; rfl
      obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      have hfe : Feas L (y + ((R + |y i| + 1) / u i) • u) := fun l hl => by
        rw [Atom.val_add_smul, hno l hl, mul_zero, add_zero]; exact hy l hl
      have h0 := hb _ hfe i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi] at h0
      have h1 := le_abs_self (y i + (R + |y i| + 1))
      have h2 := neg_abs_le (y i)
      linarith
    obtain ⟨l₁, hl₁, hl₁u⟩ := hmove
    -- a direction `w = ± u` with some atom increasing
    obtain ⟨w, hwV, hw0, hwpos⟩ : ∃ w : Fin d → ℝ, (∀ v ∈ V, v ⬝ᵥ w = 0) ∧ w j₀ = 0 ∧
        ∃ l ∈ L, 0 < l.vec ⬝ᵥ w := by
      rcases hl₁u.lt_or_gt with hneg | hpos
      · refine ⟨-u, fun v hv => by rw [dotProduct_neg, hVu v hv, neg_zero], by simp [hu0],
          l₁, hl₁, by rw [dotProduct_neg]; linarith⟩
      · exact ⟨u, hVu, hu0, l₁, hl₁, hpos⟩
    have hwt : ∀ l ∈ L, l.val y = 0 → l.vec ⬝ᵥ w = 0 := fun l hl h0 => hwV _ (hA l hl h0)
    set T := (L.filter fun l => 0 < l.vec ⬝ᵥ w).toFinset
    have hT : T.Nonempty := by
      obtain ⟨l, hl, h⟩ := hwpos
      exact ⟨l, by simp [T, hl, h]⟩
    obtain ⟨l₂, hl₂T, hl₂min⟩ := T.exists_min_image (fun l => -l.val y / (l.vec ⬝ᵥ w)) hT
    simp only [T, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hl₂T
    set s := -l₂.val y / (l₂.vec ⬝ᵥ w)
    have hpos₂ := hl₂T.2
    have hs : ∀ l ∈ L, l.val (y + s • w) ≤ 0 := by
      intro l hl
      rw [Atom.val_add_smul]
      rcases le_or_gt (l.vec ⬝ᵥ w) 0 with hle | hgt
      · have : 0 ≤ s := div_nonneg (by linarith [hy l₂ hl₂T.1]) hpos₂.le
        nlinarith [hy l hl]
      · have := hl₂min l (by simp [T, hl, hgt])
        have e : s * (l.vec ⬝ᵥ w) ≤ -l.val y := by
          calc s * (l.vec ⬝ᵥ w) ≤ -l.val y / (l.vec ⬝ᵥ w) * (l.vec ⬝ᵥ w) :=
                mul_le_mul_of_nonneg_right this hgt.le
            _ = -l.val y := div_mul_cancel₀ _ hgt.ne'
        linarith
    have hl₂0 : l₂.val (y + s • w) = 0 := by
      rw [Atom.val_add_smul, div_mul_cancel₀ _ hpos₂.ne']; ring
    have hl₂V : l₂.vec ∉ V := fun h => by have := hwV _ h; linarith
    have hy0 : (y + s • w) j₀ = y j₀ := by simp [hw0]
    have hrows : ∀ j, (Fin.snoc (α := fun _ => Atom d) rows l₂ j) ∈ L ∧
        (Fin.snoc (α := fun _ => Atom d) rows l₂ j).val (y + s • w) = 0 := by
      intro j
      induction j using Fin.lastCases with
      | last => simpa using ⟨hl₂T.1, hl₂0⟩
      | cast j =>
        simp only [Fin.snoc_castSucc]
        refine ⟨(hr j).1, ?_⟩
        rw [Atom.val_add_smul, (hr j).2,
          hwV _ (Submodule.subset_span ⟨j, rfl⟩), mul_zero, add_zero]
    have hli' : LinearIndependent ℝ
        (fun j => (Fin.snoc (α := fun _ => Atom d) rows l₂ j).vec) := by
      have : (fun j => (Fin.snoc (α := fun _ => Atom d) rows l₂ j).vec) =
          Fin.snoc (fun j => (rows j).vec) l₂.vec := by
        ext j : 1
        induction j using Fin.lastCases <;> simp
      rw [this]
      exact hli.finSnoc hl₂V
    obtain ⟨y', rows', h1, h2, h3, h4⟩ := ih (k + 1) (by omega) (by omega) (y + s • w)
      (Fin.snoc (α := fun _ => Atom d) rows l₂) hs (fun z hz => hy0 ▸ hmin z hz) hrows hli'
    exact ⟨y', rows', h1, h2.trans hy0, h3, h4⟩

theorem cramer_mulVec_self {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (y : n → ℝ) : cramer A (A *ᵥ y) = A.det • y := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- **A positive minimum of a coordinate over a bounded polyhedron is at least
`1 / (d! M ^ d)`.** -/
theorem min_bound (L : List (Atom d)) (M : ℕ) (hM : Atom.Bound M L)
    (hne : ∃ y, Feas L y) (R : ℝ) (hb : ∀ y, Feas L y → ∀ i, |y i| ≤ R) (j₀ : Fin d)
    (hpos : ∀ y, Feas L y → 0 < y j₀) :
    ∀ y, Feas L y → 1 / ((d.factorial : ℝ) * M ^ d) ≤ y j₀ := by
  -- a minimizer
  have hcpt : IsCompact {y | Feas L y} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_feas L) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max R 0, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (hb y hy i).trans (le_max_left _ _)
  obtain ⟨y₀, hy₀, hmin⟩ := hcpt.exists_isMinOn hne (continuous_apply j₀).continuousOn
  obtain ⟨y, rows, hy, hyy, hr, hli⟩ := vertex_aux L R hb j₀ d 0 (by omega) (by omega) y₀
    Fin.elim0 hy₀ (fun z hz => hmin hz) (fun j => j.elim0) (linearIndependent_empty_type)
  -- Cramer
  let A : Matrix (Fin d) (Fin d) ℤ := fun j i => (rows j).a i
  let Ar : Matrix (Fin d) (Fin d) ℝ := A.map (Int.castRingHom ℝ)
  have hAr : Ar.row = fun j => (rows j).vec := by ext j i; rfl
  have hunit : IsUnit Ar := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hAr ▸ hli
  have hdet : Ar.det ≠ 0 := (isUnit_iff_isUnit_det Ar |>.1 hunit).ne_zero
  have hdetA : Ar.det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  let b : Fin d → ℤ := fun j => -(rows j).c
  have hmul : Ar *ᵥ y = fun j => ((b j : ℤ) : ℝ) := by
    ext j
    have := (hr j).2
    rw [Atom.val_eq] at this
    have e : (Ar *ᵥ y) j = (rows j).vec ⬝ᵥ y := rfl
    simp only [b, Int.cast_neg]
    rw [e]
    linarith
  have hcr := cramer_mulVec_self Ar y
  rw [hmul] at hcr
  have hj := congrFun hcr j₀
  rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at hj
  have hupd : Ar.updateCol j₀ (fun j => ((b j : ℤ) : ℝ)) =
      (A.updateCol j₀ b).map (Int.castRingHom ℝ) := by
    rw [map_updateCol]; rfl
  have hmd := (Int.castRingHom ℝ).map_det (A.updateCol j₀ b)
  rw [RingHom.mapMatrix_apply] at hmd
  rw [hupd, ← hmd, hdetA, eq_intCast] at hj
  -- `det A * y j₀` is a nonzero integer
  have hA0 : A.det ≠ 0 := by
    intro h; apply hdet; rw [hdetA, h, Int.cast_zero]
  have hyp := hpos y hy
  have hN : (A.updateCol j₀ b).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hj
    rcases mul_eq_zero.1 hj.symm with h1 | h1
    · exact hA0 (by exact_mod_cast h1)
    · linarith
  have h1 : (1 : ℝ) ≤ |(A.det : ℝ)| * y j₀ := by
    have : (1 : ℝ) ≤ |(((A.updateCol j₀ b).det : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
    rw [hj, abs_mul, abs_of_pos hyp] at this
    exact this
  -- Hadamard-type bound
  have hle : |A.det| ≤ (d.factorial : ℤ) * M ^ d := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (M : ℤ)) (A := A) fun j i => hM _
      (by simpa using (hr j).1) i
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  have hle' : |(A.det : ℝ)| ≤ (d.factorial : ℝ) * M ^ d := by
    rw [← Int.cast_abs]; exact_mod_cast hle
  have hApos : 0 < |(A.det : ℝ)| := abs_pos.2 (by exact_mod_cast hA0)
  intro z hz
  have hyz : y j₀ ≤ z j₀ := hyy ▸ hmin hz
  calc 1 / ((d.factorial : ℝ) * M ^ d) ≤ 1 / |(A.det : ℝ)| :=
        one_div_le_one_div_of_le hApos hle'
    _ ≤ y j₀ := by rw [div_le_iff₀ hApos]; linarith
    _ ≤ z j₀ := hyz

/-- The points satisfying one atom of each clause. -/
def Sat (C : List (List (Atom d))) (y : Fin d → ℝ) : Prop := ∀ cl ∈ C, ∃ l ∈ cl, l.Holds y

theorem val_combo (l : Atom d) (z y : Fin d → ℝ) (s : ℝ) :
    l.val ((1 - s) • z + s • y) = (1 - s) * l.val z + s * l.val y := by
  rw [Atom.val_eq, Atom.val_eq, Atom.val_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **On a closed bounded set given by clauses of atoms, a positive coordinate is at least
`1 / (d! M ^ d)`.** -/
theorem cnf_bound (C : List (List (Atom d))) (M : ℕ) (hM : ∀ cl ∈ C, Atom.Bound M cl)
    (hS : IsClosed {y | Sat C y}) (R : ℝ) (hb : ∀ y, Sat C y → ∀ i, |y i| ≤ R) (j₀ : Fin d)
    (hpos : ∀ y, Sat C y → 0 < y j₀) :
    ∀ y, Sat C y → 1 / ((d.factorial : ℝ) * M ^ d) ≤ y j₀ := by
  intro y hy
  choose f hf using hy
  let cell : List (Atom d) := C.attach.map fun cl => f cl.1 cl.2
  have hmemc : ∀ cl (hcl : cl ∈ C), f cl hcl ∈ cell := fun cl hcl =>
    List.mem_map.2 ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩
  have hcell : ∀ l ∈ cell, l.Holds y ∧ ∃ cl ∈ C, l ∈ cl := by
    intro l hl
    obtain ⟨⟨cl, hcl⟩, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨(hf cl hcl).2, cl, hcl, (hf cl hcl).1⟩
  have hsub : ∀ z, Feas cell z → Sat C z := by
    intro z hz
    have hmem : ∀ s ∈ Set.Ioc (0 : ℝ) 1, Sat C ((1 - s) • z + s • y) := by
      intro s hs cl hcl
      refine ⟨f cl hcl, (hf cl hcl).1, ?_⟩
      have h1 := hz _ (hmemc cl hcl)
      have h2 := (hf cl hcl).2
      have hs0 : 0 ≤ 1 - s := by linarith [hs.2]
      unfold Atom.Holds at h2 ⊢
      rw [val_combo]
      by_cases hst : (f cl hcl).strict = true
      · rw [if_pos hst] at h2 ⊢
        nlinarith [hs.1]
      · rw [if_neg hst] at h2 ⊢
        nlinarith [hs.1]
    have hc : Continuous fun s : ℝ => (1 - s) • z + s • y := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [sub_zero, one_smul, zero_smul, add_zero] at ht
    exact hS.mem_of_tendsto ht (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hmem)
  have hbd : Atom.Bound M cell := by
    intro l hl
    obtain ⟨-, cl, hcl, hl'⟩ := hcell l hl
    exact hM cl hcl l hl'
  exact min_bound cell M hbd ⟨y, fun l hl => (hcell l hl).1.weak⟩ R
    (fun z hz => hb z (hsub z hz)) j₀ (fun z hz => hpos z (hsub z hz)) y
    (fun l hl => (hcell l hl).1.weak)

end Hull.Cham
