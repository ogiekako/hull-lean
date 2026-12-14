import Cham.Frame

/-!
# More on tilings: separation, areas and cancellation in both directions

Tools to show that explicit pieces tile a convex polygon, and what a tiling gives: disjoint
interiors from a separating line or a vertical order (`disj_of_sep`, `disj_of_below`), from
finite unions (`disjoint_interior_biUnion`), the sum of the areas (`sum_volume_le`), and
horizontal cancellation with the bottom slices (`cancel_ge`), obtained from the top version by
reflecting in a horizontal line.
-/

namespace Hull.Cham

open Set Matrix MeasureTheory

noncomputable section

/-! ## Disjoint interiors -/

theorem disj_of_sep {A B : Set P} {n : P} {c : ℝ} (hn : n ≠ 0) (hA : ∀ y ∈ A, n ⬝ᵥ y ≤ c)
    (hB : ∀ y ∈ B, c ≤ n ⬝ᵥ y) : Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 isOpen_interior p hpA
  obtain ⟨ε', hε', hεB⟩ := Metric.isOpen_iff.1 isOpen_interior p hpB
  set δ := min ε ε' / (2 * (‖n‖ + 1))
  have hδ : 0 < δ := by positivity
  have hsmall : ‖δ • n‖ < min ε ε' := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg n, lt_min hε hε']
  have h1 := hA _ (interior_subset (hεA (show dist (p + δ • n) p < ε by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hsmall.trans_le (min_le_left _ _))))
  have h2 := hB _ (interior_subset (hεB (show dist (p - δ • n) p < ε' by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hsmall.trans_le (min_le_right _ _))))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h2
  nlinarith [dot_self_pos hn]

theorem disj_of_below {A B : Set P} (h : ∀ p ∈ A, ∀ q ∈ B, p 0 = q 0 → p 1 ≤ q 1) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 isOpen_interior p hpA
  obtain ⟨ε', hε', hεB⟩ := Metric.isOpen_iff.1 isOpen_interior p hpB
  set δ := min ε ε' / 2
  have hδ : 0 < δ := by positivity
  have hn : ‖(![0, δ] : P)‖ < min ε ε' := by
    have : ‖(![0, δ] : P)‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ.le).2 fun c => by
      fin_cases c <;> simp [abs_of_pos hδ, hδ.le]
    have : δ < min ε ε' := by simp only [δ]; linarith [lt_min hε hε']
    linarith
  have h1 := interior_subset (hεA (show dist (p + ![0, δ]) p < ε by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hn.trans_le (min_le_left _ _)))
  have h2 := interior_subset (hεB (show dist (p - ![0, δ]) p < ε' by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn.trans_le (min_le_right _ _)))
  have := h _ h1 _ h2 (by simp)
  simp at this
  linarith

/-- A nonempty open set covered by finitely many closed sets meets the interior of one of them. -/
theorem exists_inter_interior {ι : Type*} (s : Finset ι) (A : ι → Set P)
    (hA : ∀ i, IsClosed (A i)) {O : Set P} (hO : IsOpen O) (hne : O.Nonempty)
    (hsub : O ⊆ ⋃ i ∈ s, A i) : ∃ i ∈ s, (O ∩ interior (A i)).Nonempty := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    simpa using hsub hx
  | insert i s hi ih =>
    by_cases h : (O \ A i).Nonempty
    · obtain ⟨j, hj, hne'⟩ := ih (hO.sdiff (hA i)) h (fun x hx => by
        have := hsub hx.1
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at this
        rcases this with h' | h'
        · exact absurd h' hx.2
        · exact h')
      exact ⟨j, Finset.mem_insert_of_mem hj, hne'.mono (inter_subset_inter_left _ sdiff_subset)⟩
    · have hOA : O ⊆ A i := fun x hx => by
        by_contra h'
        exact h ⟨x, hx, h'⟩
      refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
      rw [inter_eq_left.2 (interior_maximal hOA hO)]
      exact hne

/-- Finite unions of closed sets whose interiors are pairwise disjoint across the two families
have disjoint interiors. -/
theorem disjoint_interior_biUnion {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (A : ι → Set P)
    (B : κ → Set P) (hA : ∀ i, IsClosed (A i)) (hB : ∀ j, IsClosed (B j))
    (h : ∀ i ∈ s, ∀ j ∈ s', Disjoint (interior (A i)) (interior (B j))) :
    Disjoint (interior (⋃ i ∈ s, A i)) (interior (⋃ j ∈ s', B j)) := by
  by_contra hne
  rw [Set.not_disjoint_iff_nonempty_inter] at hne
  set O := interior (⋃ i ∈ s, A i) ∩ interior (⋃ j ∈ s', B j)
  have hO : IsOpen O := isOpen_interior.inter isOpen_interior
  obtain ⟨i, hi, hi'⟩ := exists_inter_interior s A hA hO hne
    (inter_subset_left.trans interior_subset)
  obtain ⟨j, hj, hj'⟩ := exists_inter_interior s' B hB (hO.inter isOpen_interior) hi'
    ((inter_subset_left.trans inter_subset_right).trans interior_subset)
  obtain ⟨x, ⟨-, hxA⟩, hxB⟩ := hj'
  exact Set.disjoint_left.1 (h i hi j hj) hxA hxB

/-! ## Areas -/

theorem volume_hSet_eq_interior (L : RRep) : volume (HSet L) = volume (interior (HSet L)) := by
  apply le_antisymm
  · calc volume (HSet L) = volume (closure (HSet L)) := by rw [(isClosed_hSet L).closure_eq]
      _ = volume (interior (HSet L) ∪ frontier (HSet L)) := by
          rw [closure_eq_interior_union_frontier]
      _ ≤ volume (interior (HSet L)) + volume (frontier (HSet L)) := measure_union_le _ _
      _ = _ := by rw [(convex_hSet L).addHaar_frontier volume, add_zero]
  · exact measure_mono interior_subset

/-- Pieces with disjoint interiors inside `S` have total area at most that of `S`. -/
theorem sum_volume_le {ι : Type*} [Fintype ι] {L : ι → RRep} (hd : Disj L) {S : Set P}
    (hS : ∀ k, HSet (L k) ⊆ S) : ∑ k, volume (HSet (L k)) ≤ volume S := by
  classical
  simp only [volume_hSet_eq_interior]
  rw [← measure_biUnion_finset (s := Finset.univ) (fun i _ j _ hij => hd i j hij)
    (fun k _ => isOpen_interior.measurableSet)]
  exact measure_mono (iUnion₂_subset fun k _ => interior_subset.trans (hS k))

/-! ## Reflection in the horizontal axis -/

def σf (y : P) : P := ![y 0, -y 1]

theorem σf_σf (y : P) : σf (σf y) = y := by
  funext i; fin_cases i <;> simp [σf]

theorem continuous_σf : Continuous σf :=
  continuous_pi fun i => by fin_cases i <;> simp [σf] <;> fun_prop

def σh : P ≃ₜ P := ⟨⟨σf, σf, σf_σf, σf_σf⟩, continuous_σf, continuous_σf⟩

/-- The reflected half-plane representation. -/
def refl (L : RRep) : RRep := L.map fun q => (![q.1 0, -q.1 1], q.2)

theorem hSet_refl (L : RRep) : HSet (refl L) = σf ⁻¹' HSet L := by
  ext y
  simp only [HSet, refl, List.mem_map, mem_setOf_eq, mem_preimage, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun q _ => ?_
  rw [dot_two, dot_two]
  simp [σf]

theorem slice_refl (L : RRep) (h : ℝ) : slice (HSet (refl L)) h = slice (HSet L) (-h) := by
  ext s
  simp only [slice, hSet_refl, mem_setOf_eq, mem_preimage]
  have : σf ![s, h] = ![s, -h] := by funext i; fin_cases i <;> simp [σf]
  rw [this]

theorem interior_refl (L : RRep) : interior (HSet (refl L)) = σf ⁻¹' interior (HSet L) := by
  rw [hSet_refl]
  exact (σh.preimage_interior _).symm

section Refl

variable {ι : Type*} {L : ι → RRep}

theorem disj_refl (hd : Disj L) : Disj fun k => refl (L k) := by
  intro i j hij
  rw [interior_refl, interior_refl]
  exact (hd i j hij).preimage σf

theorem union_refl : Union (fun k => refl (L k)) = σf ⁻¹' Union L := by
  simp only [Union, hSet_refl, preimage_iUnion]

theorem convex_union_refl (hU : Convex ℝ (Union L)) : Convex ℝ (Union fun k => refl (L k)) := by
  rw [union_refl]
  intro x hx y hy a b ha hb hab
  have e : σf (a • x + b • y) = a • σf x + b • σf y := by
    funext i; fin_cases i <;> simp [σf, mul_neg, add_comm]
  show σf (a • x + b • y) ∈ Union L
  rw [e]
  exact hU hx hy ha hb hab

end Refl

/-! ## Cancellation with the bottom slices -/

section Cancel

variable {ι : Type*} [Fintype ι] {L : ι → RRep}

/-- At a height with a point of the union below, bottom slices are covered by top slices. -/
theorem height_ge (hd : Disj L) (hU : Convex ℝ (Union L))
    (hne : ∀ k, (interior (HSet (L k))).Nonempty) (top bot : ι → ℝ)
    (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (htop' : ∀ k, ∃ y ∈ HSet (L k), y 1 = top k)
    (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1) {h : ℝ} (hbelow : ∃ z ∈ Union L, z 1 < h) :
    ∑ k ∈ Finset.univ.filter (fun k => bot k = h), volume (slice (HSet (L k)) h) ≤
      ∑ k ∈ Finset.univ.filter (fun k => top k = h), volume (slice (HSet (L k)) h) := by
  set L' : ι → RRep := fun k => refl (L k)
  have hσ : ∀ k, ∀ y ∈ HSet (L' k), σf y ∈ HSet (L k) := fun k y hy => by
    simpa [L', hSet_refl] using hy
  have hσ' : ∀ k, ∀ y ∈ HSet (L k), σf y ∈ HSet (L' k) := fun k y hy => by
    simp only [L', hSet_refl, mem_preimage, σf_σf]; exact hy
  have key := height_le (L := L') (disj_refl hd) (convex_union_refl hU)
    (fun k => by
      obtain ⟨y, hy⟩ := hne k
      exact ⟨σf y, by rw [interior_refl]; simpa [σf_σf] using hy⟩)
    (fun k => -bot k) (fun k => -top k)
    (fun k y hy => by have := hbot k _ (hσ k y hy); simp [σf] at this; linarith)
    (fun k y hy => by have := htop k _ (hσ k y hy); simp [σf] at this; linarith)
    (fun k => by
      obtain ⟨y, hy, hy'⟩ := htop' k
      exact ⟨σf y, hσ' k y hy, by simp [σf, hy']⟩)
    (h := -h) (by
      obtain ⟨z, hz, hzh⟩ := hbelow
      obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      exact ⟨σf z, mem_iUnion.2 ⟨k, hσ' k z hk⟩, by simp [σf]; linarith⟩)
  simp only [L', slice_refl, neg_neg, neg_inj] at key
  exact key

/-- Bottom slices at a common height have disjoint interiors and lie in the slice of the union. -/
theorem sum_bot_le (hd : Disj L) (hne : ∀ k, (interior (HSet (L k))).Nonempty) (bot : ι → ℝ)
    (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1) (h : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => bot k = h), volume (slice (HSet (L k)) h) ≤
      volume (slice (Union L) h) := by
  set L' : ι → RRep := fun k => refl (L k)
  have key := sum_top_slices (L := L') (disj_refl hd)
    (fun k => by
      obtain ⟨y, hy⟩ := hne k
      exact ⟨σf y, by rw [interior_refl]; simpa [σf_σf] using hy⟩)
    (fun k => -bot k)
    (fun k y hy => by
      have := hbot k _ (show σf y ∈ HSet (L k) by simpa [L', hSet_refl] using hy)
      simp [σf] at this; linarith) (-h)
  simp only [L', slice_refl, neg_neg, neg_inj] at key
  rw [key]
  refine measure_mono (iUnion₂_subset fun k _ => interior_subset.trans fun s hs => ?_)
  exact mem_iUnion.2 ⟨k, hs⟩

omit [Fintype ι] in
theorem bot_lt_top (hne : ∀ k, (interior (HSet (L k))).Nonempty) (top bot : ι → ℝ)
    (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1)
    (k : ι) : bot k < top k := by
  obtain ⟨y, hy⟩ := hne k
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have hn : ‖(![0, ε / 2] : P)‖ < ε := by
    have : ‖(![0, ε / 2] : P)‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      fin_cases c
      · simp; positivity
      · simp [abs_of_pos hε]
    linarith
  have h1 := interior_subset (hball (show dist (y + ![0, ε / 2]) y < ε by
    rw [dist_eq_norm, add_sub_cancel_left]; exact hn))
  have h2 := interior_subset (hball (show dist (y - ![0, ε / 2]) y < ε by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hn))
  have a1 := htop k _ h1
  have a2 := hbot k _ h2
  simp at a1 a2
  linarith

/-- **Horizontal cancellation, the other direction.** The bottom facets plus the top slice of the
union are at most the top facets plus the bottom slice of the union. -/
theorem cancel_ge (hd : Disj L) (hU : Convex ℝ (Union L))
    (hne : ∀ k, (interior (HSet (L k))).Nonempty) (top bot : ι → ℝ)
    (htop : ∀ k, ∀ y ∈ HSet (L k), y 1 ≤ top k) (htop' : ∀ k, ∃ y ∈ HSet (L k), y 1 = top k)
    (hbot : ∀ k, ∀ y ∈ HSet (L k), bot k ≤ y 1) (hbot' : ∀ k, ∃ y ∈ HSet (L k), y 1 = bot k)
    (Y : ℝ) (hY : ∀ k, top k ≤ Y) (Y0 : ℝ) (hY0 : ∀ k, Y0 ≤ bot k) (hY0' : ∃ k, bot k = Y0) :
    ∑ k, volume (slice (HSet (L k)) (bot k)) + volume (slice (Union L) Y) ≤
      ∑ k, volume (slice (HSet (L k)) (top k)) + volume (slice (Union L) Y0) := by
  classical
  set g : ι → ℝ → ENNReal := fun k h => volume (slice (HSet (L k)) h)
  set Bh := Finset.univ.image bot
  set Th := Finset.univ.image top
  have hlt := bot_lt_top hne top bot htop hbot
  -- bottom side, by heights
  have hB : ∑ k, g k (bot k) = ∑ h ∈ Bh, ∑ k ∈ Finset.univ.filter (fun k => bot k = h), g k h := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := bot) (t := Bh)
      (fun k _ => Finset.mem_image_of_mem bot (Finset.mem_univ k))]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  have hT : ∑ k, g k (top k) = ∑ h ∈ Th, ∑ k ∈ Finset.univ.filter (fun k => top k = h), g k h := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := top) (t := Th)
      (fun k _ => Finset.mem_image_of_mem top (Finset.mem_univ k))]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  set F : ℝ → ENNReal := fun h => ∑ k ∈ Finset.univ.filter (fun k => top k = h), g k h
  set G : ℝ → ENNReal := fun h => ∑ k ∈ Finset.univ.filter (fun k => bot k = h), g k h
  -- each bottom height
  have hstep : ∀ h ∈ Bh, G h ≤ (if h = Y0 then volume (slice (Union L) Y0) else 0) +
      (if h = Y0 then 0 else F h) := by
    intro h hh
    by_cases hh0 : h = Y0
    · rw [if_pos hh0, if_pos hh0, add_zero, ← hh0]
      exact sum_bot_le hd hne bot hbot h
    · rw [if_neg hh0, if_neg hh0, zero_add]
      obtain ⟨k0, hk0⟩ := hY0'
      obtain ⟨z, hz, hz1⟩ := hbot' k0
      obtain ⟨k1, -, rfl⟩ := Finset.mem_image.1 hh
      refine height_ge hd hU hne top bot htop htop' hbot ⟨z, mem_iUnion.2 ⟨k0, hz⟩, ?_⟩
      rw [hz1, hk0]
      exact lt_of_le_of_ne (hY0 k1) (Ne.symm hh0)
  have h1 : ∑ k, g k (bot k) ≤ volume (slice (Union L) Y0) + ∑ h ∈ Bh, (if h = Y0 then 0 else F h) := by
    rw [hB]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib]
    gcongr
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  -- the bottom heights other than `Y0` with top fibers are top heights below `Y`
  have h2 : ∑ h ∈ Bh, (if h = Y0 then 0 else F h) ≤ ∑ h ∈ Th.erase Y, F h := by
    calc ∑ h ∈ Bh, (if h = Y0 then 0 else F h) ≤ ∑ h ∈ Bh.filter (fun h => h ∈ Th.erase Y), F h := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun h hh => ?_
          by_cases h0 : h = Y0
          · rw [if_pos h0]; positivity
          rw [if_neg h0]
          by_cases h3 : h ∈ Th.erase Y
          · rw [if_pos h3]
          · rw [if_neg h3]
            -- the top fiber is empty
            have : Finset.univ.filter (fun k => top k = h) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              intro hk
              apply h3
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩⟩
              obtain ⟨k1, -, rfl⟩ := Finset.mem_image.1 hh
              intro hY'
              have := hlt k1
              linarith [hY k1]
            simp only [F, this, Finset.sum_empty, le_refl]
      _ ≤ ∑ h ∈ Th.erase Y, F h :=
          Finset.sum_le_sum_of_subset (fun h hh => (Finset.mem_filter.1 hh).2)
  -- the top height `Y`
  have h3 : volume (slice (Union L) Y) ≤ F Y := by
    have hcov : slice (Union L) Y ⊆ ⋃ k ∈ Finset.univ.filter (fun k => top k = Y),
        slice (HSet (L k)) Y := by
      intro s hs
      obtain ⟨k, hk⟩ := mem_iUnion.1 hs
      have := htop k _ hk
      simp only [cons_val_one, cons_val_fin_one] at this
      exact mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_antisymm (hY k) this⟩) hk
    exact (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
  have h4 : ∑ h ∈ Th.erase Y, F h + F Y ≤ ∑ k, g k (top k) := by
    rw [hT]
    by_cases hYT : Y ∈ Th
    · rw [Finset.sum_erase_add _ _ hYT]
    · have : F Y = 0 := by
        have : Finset.univ.filter (fun k => top k = Y) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun hk => hYT (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩)
        simp only [F, this, Finset.sum_empty]
      rw [this, add_zero, Finset.erase_eq_of_notMem hYT]
  calc ∑ k, g k (bot k) + volume (slice (Union L) Y)
      ≤ volume (slice (Union L) Y0) + ∑ h ∈ Th.erase Y, F h + F Y := by
        gcongr
        exact h1.trans (by gcongr)
    _ ≤ volume (slice (Union L) Y0) + ∑ k, g k (top k) := by
        rw [add_assoc]; gcongr
    _ = _ := add_comm _ _

end Cancel

end

end Hull.Cham

#print axioms Hull.Cham.cancel_ge
#print axioms Hull.Cham.disjoint_interior_biUnion
