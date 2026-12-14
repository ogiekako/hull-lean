import Per.RigNotch

/-!
# Gluing the cut triangles back into their cells

Given translations `t` of the full-size template pieces of the upper pocket, pass from the pieces
to the full cells (the cells with their notches filled), each translated with its cell: the cut
triangles and the anchors are split into their two notches and moved to their cells, the small
pieces (the plugs) are dropped, and the fillers are moved to prescribed positions `vL`, `vR`. The pocket minus
the moved fillers is replaced by any region `G'` that agrees with it off a null set (`Err_cells`).
The cost is the area of the small pieces and the areas swept by the moves.
-/

namespace Hull.Per

open Hull.Cham MeasureTheory Set Matrix
open scoped ENNReal symmDiff

noncomputable section

variable {π : PT} {β gm δ : ℝ}

namespace PT

def cellPart (f : PPc π → ℝ) : PPc π → ℝ
  | .cell k => f (.cell k)
  | _ => 0

def triLPart (f : PPc π → ℝ) : PPc π → ℝ
  | .triL c => f (.triL c)
  | _ => 0

def triRPart (f : PPc π → ℝ) : PPc π → ℝ
  | .triR c => f (.triR c)
  | _ => 0

def ancLPart (f : PPc π → ℝ) : PPc π → ℝ
  | .ancL a => f (.ancL a)
  | _ => 0

def ancRPart (f : PPc π → ℝ) : PPc π → ℝ
  | .ancR a => f (.ancR a)
  | _ => 0

/-- A sum over the pieces, by kind. -/
theorem sum_PPc (f : PPc π → ℝ) :
    ∑ j, f j = f .fLow + f .fRight + ∑ k, f (.cell k) + ∑ c, f (.triL c) + ∑ c, f (.triR c) +
      ∑ a, f (.ancL a) + ∑ a, f (.ancR a) + ∑ j, (if j.isSmall then f j else 0) := by
  classical
  have hc : ∑ k, f (.cell k) = ∑ j, cellPart f j :=
    Fintype.sum_of_injective PPc.cell (fun a b h => PPc.cell.inj h) _ _
      (fun j hj => by cases j <;> first | rfl | exact absurd ⟨_, rfl⟩ hj) (fun k => rfl)
  have hl : ∑ c, f (.triL c) = ∑ j, triLPart f j :=
    Fintype.sum_of_injective PPc.triL (fun a b h => PPc.triL.inj h) _ _
      (fun j hj => by cases j <;> first | rfl | exact absurd ⟨_, rfl⟩ hj) (fun k => rfl)
  have hr : ∑ c, f (.triR c) = ∑ j, triRPart f j :=
    Fintype.sum_of_injective PPc.triR (fun a b h => PPc.triR.inj h) _ _
      (fun j hj => by cases j <;> first | rfl | exact absurd ⟨_, rfl⟩ hj) (fun k => rfl)
  have hal : ∑ a, f (.ancL a) = ∑ j, ancLPart f j :=
    Fintype.sum_of_injective PPc.ancL (fun a b h => PPc.ancL.inj h) _ _
      (fun j hj => by cases j <;> first | rfl | exact absurd ⟨_, rfl⟩ hj) (fun k => rfl)
  have har : ∑ a, f (.ancR a) = ∑ j, ancRPart f j :=
    Fintype.sum_of_injective PPc.ancR (fun a b h => PPc.ancR.inj h) _ _
      (fun j hj => by cases j <;> first | rfl | exact absurd ⟨_, rfl⟩ hj) (fun k => rfl)
  have h1 : f .fLow = ∑ j, (if j = .fLow then f j else 0) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  have h2 : f .fRight = ∑ j, (if j = .fRight then f j else 0) := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [hc, hl, hr, hal, har, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp only [cellPart, triLPart, triRPart, ancLPart, ancRPart, PPc.isSmall,
    reduceCtorEq, ↓reduceIte, Bool.false_eq_true] <;> ring

theorem ind_tr (A : Set P) (v x : P) : ind (tr A v) x = ind A (x - v) := rfl

theorem L0_triL (c : Fin π.nC) : π.L0 (.triL c) = π.triL c := rfl
theorem L0_triR (c : Fin π.nC) : π.L0 (.triR c) = π.triR c := rfl
theorem L0_fLow : π.L0 .fLow = π.fLow := rfl
theorem L0_fRight : π.L0 .fRight = π.fRight := rfl
theorem L0_ancL (a : Fin π.g.nA) : π.L0 (.ancL a) = π.g.ancL a := rfl
theorem L0_ancR (a : Fin π.g.nA) : π.L0 (.ancR a) = π.g.ancR a := rfl

theorem ite_inl (k : Cell π.g.D) (c : Fin π.nC) (i : Side) (f : PPc π → P) :
    (if π.IsN k (.inl (c, i)) then ind (π.ntN k (.inl (c, i))) (f (π.pcN (.inl (c, i)))) else 0) =
      (if π.IsCut k c i then ind (π.nt k c i) (f (π.pc c i)) else 0) := by
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- **Pointwise gluing.** Off the lines of the triangles and of the anchors, the full cells count
the cells, the triangles and the anchors, up to the small pieces and the moves of the notches. -/
theorem glue_pt (h : π.CoverOK β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    (t : PPc π → P) (x : P)
    (hx : ∀ c, x - t (.triL c) ∉ π.ZL c ∧ x - t (.triR c) ∉ π.ZR c)
    (hxa : ∀ a, x - t (.ancL a) ∉ ZAL π a ∧ x - t (.ancR a) ∉ ZAR π a) :
    |∑ k, ind (π.fullS k) (x - t (.cell k)) -
        (∑ k, ind (HSet (π.L0 (.cell k))) (x - t (.cell k)) +
          ∑ c, (ind (HSet (π.triL c)) (x - t (.triL c)) +
            ind (HSet (π.triR c)) (x - t (.triR c))) +
          ∑ a, (ind (HSet (π.g.ancL a)) (x - t (.ancL a)) +
            ind (HSet (π.g.ancR a)) (x - t (.ancR a))))| ≤
      ∑ k, ind π.small (x - t (.cell k)) +
        ∑ k, ∑ z : NtI π, (if π.IsN k z then
          |ind (π.ntN k z) (x - t (.cell k)) - ind (π.ntN k z) (x - t (π.pcN z))|
          else 0) := by
  have hcs := fun k => cell_split h hK hAn k (x - t (.cell k))
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcs k).1
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hcs k).2
  simp only [Finset.sum_add_distrib] at h1 h2
  have htri : ∑ c, (ind (HSet (π.triL c)) (x - t (.triL c)) +
      ind (HSet (π.triR c)) (x - t (.triR c))) +
      ∑ a, (ind (HSet (π.g.ancL a)) (x - t (.ancL a)) +
        ind (HSet (π.g.ancR a)) (x - t (.ancR a))) =
      ∑ k, ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) (x - t (π.pcN z)) else 0) := by
    rw [Finset.sum_comm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Side.sum]
      simp only [ite_inl (f := fun j => x - t j)]
      rw [triL_sum h.grid hK c (hx c).1, triR_sum h.grid hK c (hx c).2]
      simp only [pc, Finset.sum_add_distrib]
      ring
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ASide.sum, ancL_sum h.grid hK hAn a (hxa a).1, ancR_sum h.grid hK hAn a (hxa a).2]
      simp only [pcN, apc, Finset.sum_add_distrib]
      ring
  have hAB : |∑ k, ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) (x - t (.cell k)) else 0) -
      ∑ k, ∑ z : NtI π, (if π.IsN k z then ind (π.ntN k z) (x - t (π.pcN z)) else 0)| ≤
      ∑ k, ∑ z : NtI π, (if π.IsN k z then
        |ind (π.ntN k z) (x - t (.cell k)) - ind (π.ntN k z) (x - t (π.pcN z))|
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    split_ifs <;> simp
  have hS : 0 ≤ ∑ k, ind π.small (x - t (.cell k)) :=
    Finset.sum_nonneg fun k _ => ind_nonneg' _ _
  obtain ⟨hAB1, hAB2⟩ := abs_le.1 hAB
  rw [abs_le]
  constructor <;> linarith

theorem ofReal_ind (A : Set P) (x : P) : ENNReal.ofReal (ind A x) = A.indicator 1 x := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem measurableSet_small : MeasurableSet π.small := by
  have : π.small = ⋃ j : PPc π, (if j.isSmall then HSet (π.L0 j) else ∅) := by
    ext y
    simp only [small, mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨j, hj, hy⟩
      exact ⟨j, by simp [hj, hy]⟩
    · rintro ⟨j, hy⟩
      split_ifs at hy with hj
      · exact ⟨j, hj, hy⟩
      · exact absurd hy (notMem_empty y)
  rw [this]
  exact MeasurableSet.iUnion fun j => by
    split_ifs
    · exact (isClosed_hSet _).measurableSet
    · exact MeasurableSet.empty

theorem measurableSet_nt (k : Cell π.g.D) (c : Fin π.nC) (i : Side) :
    MeasurableSet (π.nt k c i) :=
  (isClosed_hSet _).measurableSet.inter
    (measurableSet_lt measurable_const (by fun_prop : Continuous fun x : P =>
      (π.row c i).1 ⬝ᵥ x).measurable)

theorem measurableSet_ntN (k : Cell π.g.D) (z : NtI π) : MeasurableSet (π.ntN k z) :=
  (isClosed_hSet _).measurableSet.inter
    (measurableSet_lt measurable_const (by fun_prop : Continuous fun x : P =>
      (π.rowN z).1 ⬝ᵥ x).measurable)

/-- **From the pieces to the full cells.** -/
theorem Err_cells (h : π.CoverOK β) (hK : π.CutOK gm δ) {M δa : ℝ} (hAn : π.AncOK M δa)
    (t : PPc π → P)
    {G' : Set P} {vL vR : P} {Zf : Set P} (hZf : volume Zf = 0)
    (hfill : ∀ x ∉ Zf, ind (HSet π.pocket) x =
      ind G' x + ind (tr (HSet π.fLow) vL) x + ind (tr (HSet π.fRight) vR) x) :
    Err (fun k : Cell π.g.D => tr (π.fullS k) (t (.cell k))) G' ≤
      Err (fun j => tr (HSet (π.L0 j)) (t j)) (HSet π.pocket) +
        (∑ _k : Cell π.g.D, volume π.small +
          ∑ k : Cell π.g.D, ∑ z : NtI π, (if π.IsN k z then
            volume (tr (π.ntN k z) (t (.cell k)) ∆ tr (π.ntN k z) (t (π.pcN z)))
            else 0) +
          volume (tr (HSet π.fLow) vL ∆ tr (HSet π.fLow) (t .fLow)) +
          volume (tr (HSet π.fRight) vR ∆ tr (HSet π.fRight) (t .fRight)) +
          ∑ j : PPc π, (if j.isSmall then volume (HSet (π.L0 j)) else 0)) := by
  classical
  set Z : Set P := (Zf ∪ ⋃ c, (tr (π.ZL c) (t (.triL c)) ∪ tr (π.ZR c) (t (.triR c)))) ∪
    ⋃ a, (tr (ZAL π a) (t (.ancL a)) ∪ tr (ZAR π a) (t (.ancR a))) with hZdef
  have hZ : volume Z = 0 := measure_union_null (measure_union_null hZf (measure_iUnion_null fun c =>
    measure_union_null (by rw [volume_tr]; exact volume_ZL c) (by rw [volume_tr]; exact volume_ZR c)))
    (measure_iUnion_null fun a => measure_union_null (by rw [volume_tr]; exact volume_ZAL a)
      (by rw [volume_tr]; exact volume_ZAR a))
  set A1 : P → ℝ≥0∞ := fun x => ∑ k : Cell π.g.D, (tr π.small (t (.cell k))).indicator 1 x
    with hA1
  set A2 : P → ℝ≥0∞ := fun x => ∑ k : Cell π.g.D, ∑ z : NtI π,
    (if π.IsN k z then
      (tr (π.ntN k z) (t (.cell k)) ∆ tr (π.ntN k z) (t (π.pcN z))).indicator 1 x
      else 0) with hA2
  set A3 : P → ℝ≥0∞ := fun x =>
    (tr (HSet π.fLow) vL ∆ tr (HSet π.fLow) (t .fLow)).indicator 1 x with hA3
  set A4 : P → ℝ≥0∞ := fun x =>
    (tr (HSet π.fRight) vR ∆ tr (HSet π.fRight) (t .fRight)).indicator 1 x with hA4
  set A5 : P → ℝ≥0∞ := fun x =>
    ∑ j : PPc π, (if j.isSmall then (tr (HSet (π.L0 j)) (t j)).indicator 1 x else 0) with hA5
  set g : P → ℝ≥0∞ := fun x => if x ∈ Z then ⊤ else A1 x + A2 x + A3 x + A4 x + A5 x with hg
  have hmeas : ∀ j, MeasurableSet (tr (HSet (π.L0 j)) (t j)) := fun j =>
    measurableSet_tr (isClosed_hSet _).measurableSet _
  have hcl : ∀ L : RRep, MeasurableSet (HSet L) := fun L => (isClosed_hSet _).measurableSet
  refine (Err_trans hmeas (hcl π.pocket) g ?_).trans ?_
  · intro x
    by_cases hxZ : x ∈ Z
    · simp only [hg, if_pos hxZ]
      exact le_top
    simp only [hg, if_neg hxZ]
    have hxf : x ∉ Zf := fun h => hxZ (Or.inl (Or.inl h))
    have hxt : ∀ c, x - t (.triL c) ∉ π.ZL c ∧ x - t (.triR c) ∉ π.ZR c := fun c =>
      ⟨fun h => hxZ (Or.inl (Or.inr (mem_iUnion.2 ⟨c, Or.inl h⟩))),
        fun h => hxZ (Or.inl (Or.inr (mem_iUnion.2 ⟨c, Or.inr h⟩)))⟩
    have hxa : ∀ a, x - t (.ancL a) ∉ ZAL π a ∧ x - t (.ancR a) ∉ ZAR π a := fun a =>
      ⟨fun h => hxZ (Or.inr (mem_iUnion.2 ⟨a, Or.inl h⟩)),
        fun h => hxZ (Or.inr (mem_iUnion.2 ⟨a, Or.inr h⟩))⟩
    have hgl := glue_pt h hK hAn t x hxt hxa
    have hsum := sum_PPc (fun j => ind (tr (HSet (π.L0 j)) (t j)) x)
    have hfx := hfill x hxf
    have hSm : 0 ≤ ∑ j : PPc π, (if j.isSmall then ind (tr (HSet (π.L0 j)) (t j)) x else 0) :=
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact ind_nonneg' _ _
        · exact le_rfl
    have hreal : |(mult (fun k : Cell π.g.D => tr (π.fullS k) (t (.cell k))) x - ind G' x) -
        (mult (fun j => tr (HSet (π.L0 j)) (t j)) x - ind (HSet π.pocket) x)| ≤
        ∑ k, ind π.small (x - t (.cell k)) +
        ∑ k, ∑ z : NtI π, (if π.IsN k z then
          |ind (π.ntN k z) (x - t (.cell k)) - ind (π.ntN k z) (x - t (π.pcN z))|
          else 0) +
        |ind (tr (HSet π.fLow) vL) x - ind (tr (HSet π.fLow) (t .fLow)) x| +
        |ind (tr (HSet π.fRight) vR) x - ind (tr (HSet π.fRight) (t .fRight)) x| +
        ∑ j : PPc π, (if j.isSmall then ind (tr (HSet (π.L0 j)) (t j)) x else 0) := by
      have e1 : mult (fun k : Cell π.g.D => tr (π.fullS k) (t (.cell k))) x =
          ∑ k, ind (π.fullS k) (x - t (.cell k)) := rfl
      have e2 : mult (fun j => tr (HSet (π.L0 j)) (t j)) x =
          ∑ j, ind (tr (HSet (π.L0 j)) (t j)) x := rfl
      rw [e1, e2, hsum, hfx]
      simp only [ind_tr, L0_triL, L0_triR, L0_fLow, L0_fRight, L0_ancL, L0_ancR,
        Finset.sum_add_distrib] at hgl hSm ⊢
      have hl1 := le_abs_self (ind (HSet π.fLow) (x - vL) - ind (HSet π.fLow) (x - t .fLow))
      have hl2 := neg_abs_le (ind (HSet π.fLow) (x - vL) - ind (HSet π.fLow) (x - t .fLow))
      have hr1 := le_abs_self (ind (HSet π.fRight) (x - vR) - ind (HSet π.fRight) (x - t .fRight))
      have hr2 := neg_abs_le (ind (HSet π.fRight) (x - vR) - ind (HSet π.fRight) (x - t .fRight))
      obtain ⟨hg1, hg2⟩ := abs_le.1 hgl
      rw [abs_le]
      constructor <;> linarith
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    have hn1 : 0 ≤ ∑ k, ind π.small (x - t (.cell k)) :=
      Finset.sum_nonneg fun k _ => ind_nonneg' _ _
    have hn2 : 0 ≤ ∑ k, ∑ z : NtI π, (if π.IsN k z then
        |ind (π.ntN k z) (x - t (.cell k)) - ind (π.ntN k z) (x - t (π.pcN z))|
        else 0) :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact abs_nonneg _
        · exact le_rfl
    rw [ENNReal.ofReal_add (by positivity) hSm, ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add hn1 hn2,
      ofReal_abs_ind_sub_le, ofReal_abs_ind_sub_le]
    congr 4
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ => ind_nonneg' _ _]
      exact Finset.sum_congr rfl fun k _ => ofReal_ind (tr π.small (t (.cell k))) x
    · rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact abs_nonneg _
        · exact le_rfl]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun z _ => by
        split_ifs
        · exact abs_nonneg _
        · exact le_rfl]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs
      · exact ofReal_abs_ind_sub_le (tr (π.ntN k z) (t (.cell k)))
          (tr (π.ntN k z) (t (π.pcN z))) x
      · simp
    · rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by
        split_ifs
        · exact ind_nonneg' _ _
        · exact le_rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact ofReal_ind _ x
      · simp
  · -- the integral
    gcongr
    have hae : g =ᵐ[volume] fun x => A1 x + A2 x + A3 x + A4 x + A5 x := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with x hx
      simp only [hg, if_neg hx]
    rw [lintegral_congr_ae hae]
    have hm1 : Measurable A1 := Finset.measurable_sum _ fun k _ =>
      measurable_one.indicator (measurableSet_tr measurableSet_small _)
    have hm2 : Measurable A2 := Finset.measurable_sum _ fun k _ =>
      Finset.measurable_sum _ fun z _ => Measurable.ite (MeasurableSet.const _)
        (measurable_one.indicator ((measurableSet_tr (measurableSet_ntN _ _) _).symmDiff
          (measurableSet_tr (measurableSet_ntN _ _) _))) measurable_const
    have hm3 : Measurable A3 := measurable_one.indicator
      ((measurableSet_tr (hcl _) _).symmDiff (measurableSet_tr (hcl _) _))
    have hm4 : Measurable A4 := measurable_one.indicator
      ((measurableSet_tr (hcl _) _).symmDiff (measurableSet_tr (hcl _) _))
    have hm5 : Measurable A5 := Finset.measurable_sum _ fun j _ =>
      Measurable.ite (MeasurableSet.const _) (measurable_one.indicator (hmeas j)) measurable_const
    rw [lintegral_add_right _ hm5, lintegral_add_right _ hm4, lintegral_add_right _ hm3,
      lintegral_add_right _ hm2]
    refine le_of_eq ?_
    congr 1
    congr 1
    congr 1
    congr 1
    · simp only [hA1]
      rw [lintegral_finsetSum _ fun k _ =>
        measurable_one.indicator (measurableSet_tr measurableSet_small _)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [lintegral_indicator_one (measurableSet_tr measurableSet_small _), volume_tr]
    · simp only [hA2]
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : π.IsN k z
          · simp only [if_pos hz]
            exact lintegral_indicator_one ((measurableSet_tr (measurableSet_ntN _ _) _).symmDiff
              (measurableSet_tr (measurableSet_ntN _ _) _))
          · simp only [if_neg hz, lintegral_zero]
        · intro z _
          exact Measurable.ite (MeasurableSet.const _)
            (measurable_one.indicator ((measurableSet_tr (measurableSet_ntN _ _) _).symmDiff
              (measurableSet_tr (measurableSet_ntN _ _) _))) measurable_const
      · intro k _
        exact Finset.measurable_sum _ fun z _ => Measurable.ite (MeasurableSet.const _)
          (measurable_one.indicator ((measurableSet_tr (measurableSet_ntN _ _) _).symmDiff
            (measurableSet_tr (measurableSet_ntN _ _) _))) measurable_const
    · exact lintegral_indicator_one ((measurableSet_tr (hcl _) _).symmDiff
        (measurableSet_tr (hcl _) _))
    · exact lintegral_indicator_one ((measurableSet_tr (hcl _) _).symmDiff
        (measurableSet_tr (hcl _) _))
    · simp only [hA5]
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.isSmall
        · simp only [if_pos hj]
          rw [lintegral_indicator_one (hmeas j), volume_tr]
        · simp only [if_neg hj, lintegral_zero]
      · intro j _
        exact Measurable.ite (MeasurableSet.const _) (measurable_one.indicator (hmeas j))
          measurable_const

/-! ## The region left by the fillers -/

theorem ind_split3 {A B C D : Set P} {x : P} (h : x ∈ A ↔ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (hBC : ¬(x ∈ B ∧ x ∈ C)) (hBD : ¬(x ∈ B ∧ x ∈ D)) (hCD : ¬(x ∈ C ∧ x ∈ D)) :
    ind A x = ind B x + ind C x + ind D x := by
  by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> by_cases hD : x ∈ D <;> simp_all [ind]

/-- The grid region in the displayed order of the fillers. -/
def boxD (π : PT) : Set P := {x | 0 ≤ x 0 ∧ x 0 ≤ π.N ∧ 0 ≤ x 1 ∧ x 1 ≤ π.N}

/-- The lines along which the displayed region meets the fillers. -/
def ZD (π : PT) : Set P := {x : P | (![0, 1] : P) ⬝ᵥ x = 0} ∪ {x : P | (![1, 0] : P) ⬝ᵥ x = π.N}

/-- The grid region in the reversed order of the fillers. -/
def boxR (π : PT) : Set P := {x | 0 ≤ x 0 ∧ x 0 ≤ 5 * π.N / 12 ∧ -(7 * π.N / 5) ≤ x 1 ∧ x 1 ≤ π.N}

def ZR' (π : PT) : Set P :=
  {x : P | (![1, 0] : P) ⬝ᵥ x = 5 * π.N / 12} ∪ {x : P | (![0, 1] : P) ⬝ᵥ x = -(7 * π.N / 5)}

/-- The positions of the fillers in the reversed order. -/
def vLR (π : PT) : P := ![5 * π.N / 12, π.N]
def vRR (π : PT) : P := ![-π.N, -(12 * π.N / 5)]

theorem volume_ZD : volume π.ZD = 0 :=
  measure_union_null (volume_line (ne_zero_of_one (by simp)) _)
    (volume_line (ne_zero_of_zero (by simp)) _)

theorem volume_ZR' : volume π.ZR' = 0 :=
  measure_union_null (volume_line (ne_zero_of_zero (by simp)) _)
    (volume_line (ne_zero_of_one (by simp)) _)

/-- **The displayed order**: off two lines, the pocket is the grid region and the two fillers. -/
theorem fill_disp (hN : 0 ≤ π.N) : ∀ x ∉ π.ZD, ind (HSet π.pocket) x =
    ind π.boxD x + ind (tr (HSet π.fLow) 0) x + ind (tr (HSet π.fRight) 0) x := by
  intro x hx
  simp only [ZD, mem_union, mem_setOf_eq, dot_vec, not_or] at hx
  have h1 : x 1 ≠ 0 := by intro e; apply hx.1; simp [e]
  have h0 : x 0 ≠ π.N := by intro e; apply hx.2; simp [e]
  apply ind_split3
  · simp only [tr, sub_zero, mem_setOf_eq, mem_pocket, mem_fLow, mem_fRight, boxD]
    constructor
    · rintro ⟨a, b, c⟩
      rcases lt_or_gt_of_ne h1 with e1 | e1
      · exact Or.inr (Or.inl ⟨a, e1.le, c⟩)
      · rcases lt_or_gt_of_ne h0 with e0 | e0
        · exact Or.inl ⟨a, e0.le, e1.le, b⟩
        · exact Or.inr (Or.inr ⟨e0.le, b, c⟩)
    · rintro (⟨a, b, c, d⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, d, by linarith⟩
      · exact ⟨a, by linarith, c⟩
      · exact ⟨by linarith, b, c⟩
  · simp only [tr, sub_zero, mem_setOf_eq, mem_fLow, boxD]
    rintro ⟨⟨-, -, a, -⟩, -, b, -⟩
    exact h1 (le_antisymm b a)
  · simp only [tr, sub_zero, mem_setOf_eq, mem_fRight, boxD]
    rintro ⟨⟨-, a, -, -⟩, b, -, -⟩
    exact h0 (le_antisymm a b)
  · simp only [tr, sub_zero, mem_setOf_eq, mem_fLow, mem_fRight]
    rintro ⟨⟨-, a, b⟩, c, -, -⟩
    exact h0 (le_antisymm (by linarith) c)

/-- **The reversed order**: off two lines, the pocket is the region `[0, 5N/12] × [-7N/5, N]`
and the two moved fillers. -/
theorem fill_rev (hN : 0 ≤ π.N) : ∀ x ∉ π.ZR', ind (HSet π.pocket) x =
    ind π.boxR x + ind (tr (HSet π.fLow) π.vLR) x + ind (tr (HSet π.fRight) π.vRR) x := by
  intro x hx
  simp only [ZR', mem_union, mem_setOf_eq, dot_vec, not_or] at hx
  have h0 : x 0 ≠ 5 * π.N / 12 := by intro e; apply hx.1; simp [e]
  have h1 : x 1 ≠ -(7 * π.N / 5) := by intro e; apply hx.2; simp [e]
  have e0 : (x - π.vLR) 0 = x 0 - 5 * π.N / 12 := by simp [vLR]
  have e1 : (x - π.vLR) 1 = x 1 - π.N := by simp [vLR]
  have f0 : (x - π.vRR) 0 = x 0 + π.N := by simp [vRR]
  have f1 : (x - π.vRR) 1 = x 1 + 12 * π.N / 5 := by simp [vRR]
  apply ind_split3
  · simp only [tr, mem_setOf_eq, mem_pocket, mem_fLow, mem_fRight, boxR, e0, e1, f0, f1]
    constructor
    · rintro ⟨a, b, c⟩
      rcases lt_or_gt_of_ne h1 with g1 | g1
      · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · rcases lt_or_gt_of_ne h0 with g0 | g0
        · exact Or.inl ⟨a, g0.le, g1.le, b⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rintro (⟨a, b, c, d⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, d, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [tr, mem_setOf_eq, mem_fLow, boxR, e0, e1]
    rintro ⟨⟨-, a, -, -⟩, b, -, -⟩
    exact h0 (le_antisymm a (by linarith))
  · simp only [tr, mem_setOf_eq, mem_fRight, boxR, f0, f1]
    rintro ⟨⟨-, -, a, -⟩, -, b, -⟩
    exact h1 (le_antisymm (by linarith) a)
  · simp only [tr, mem_setOf_eq, mem_fLow, mem_fRight, e0, e1, f0, f1]
    rintro ⟨⟨a, -, b⟩, -, c, -⟩
    exact h0 (le_antisymm (by linarith) (by linarith))

end PT

end

end Hull.Per
