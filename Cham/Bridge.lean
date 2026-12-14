import Cham.TmplGrid

/-!
# From real half-planes to the integer form of the locking lemma

The locking lemma (`Cham.Lock`) takes pieces as lists of integer half-planes and the uniqueness of
the tiling in the form `Unique`. The template is written with real half-planes (`RRep`). When every
coefficient becomes an integer after multiplying by one positive number `D`, the scaled rows give
the same pieces, and the uniqueness of the template (`Tmpl.unique`) gives `Unique`.
-/

namespace Hull.Cham

open Set

noncomputable section

/-- An integer row as a real row. -/
def zRow (p : (Fin 2 → ℤ) × ℤ) : P × ℝ := (fun c => (p.1 c : ℝ), (p.2 : ℝ))

/-- Integer rows as real rows. -/
def toR (K : HRep) : RRep := K.map zRow

theorem dot_zRow (p : (Fin 2 → ℤ) × ℤ) (x : P) : (zRow p).1 ⬝ᵥ x = dotZ p.1 x := by
  rw [dot_two]; rfl

theorem kset_eq {N : ℕ} (K : Fin N → HRep) (i : Fin N) : Kset K i = HSet (toR (K i)) := by
  ext x
  simp only [Kset, Outer, HSet, toR, List.forall_mem_map, mem_setOf_eq, dot_zRow, sub_zero,
    zero_mul, add_zero]
  rfl

/-- A point of the interior of a piece satisfies every row with a nonzero normal strictly. -/
theorem lt_of_mem_interior {L : RRep} {q : P × ℝ} (hq : q ∈ L) (hn : q.1 ≠ 0) {x : P}
    (hx : x ∈ interior (HSet L)) : q.1 ⬝ᵥ x < q.2 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hpos := dot_self_pos hn
  have hnn : 0 < ‖q.1‖ := norm_pos_iff.2 hn
  set s := ε / (2 * ‖q.1‖) with hs
  have hs0 : 0 < s := by positivity
  have hmem : x + s • q.1 ∈ HSet L := interior_subset (hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le,
      hs, div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_assoc, div_self hnn.ne']
    linarith))
  have := hmem q hq
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  nlinarith

/-- An integer row with the same half-plane as `D • q`. -/
def intRow (D : ℝ) (q : P × ℝ) : (Fin 2 → ℤ) × ℤ := (fun c => round (D * q.1 c), round (D * q.2))

/-- Rows that become integers after multiplying by `D`. -/
def Integral (D : ℝ) (q : P × ℝ) : Prop := (∀ c, ∃ z : ℤ, D * q.1 c = z) ∧ ∃ z : ℤ, D * q.2 = z

theorem zRow_intRow {D : ℝ} {q : P × ℝ} (h : Integral D q) : zRow (intRow D q) = (D • q.1, D * q.2) := by
  obtain ⟨h1, z, hz⟩ := h
  refine Prod.ext (funext fun c => ?_) ?_
  · obtain ⟨w, hw⟩ := h1 c
    simp only [zRow, intRow, Pi.smul_apply, smul_eq_mul, hw, round_intCast]
  · simp only [zRow, intRow, hz, round_intCast]

theorem hSet_intRow {D : ℝ} (hD : 0 < D) {L : RRep} (h : ∀ q ∈ L, Integral D q) :
    HSet (toR (L.map (intRow D))) = HSet L := by
  ext x
  simp only [HSet, toR, List.map_map, List.forall_mem_map, mem_setOf_eq, Function.comp]
  refine forall₂_congr fun q hq => ?_
  rw [zRow_intRow (h q hq)]
  dsimp only
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_iff_of_pos_left hD

theorem ne_zero_intRow {D : ℝ} (hD : 0 < D) {q : P × ℝ} (h : Integral D q) (hn : q.1 ≠ 0) :
    (intRow D q).1 ≠ 0 := by
  intro e
  apply hn
  have := congrArg Prod.fst (zRow_intRow h)
  rw [show zRow (intRow D q) = ((fun c => ((intRow D q).1 c : ℝ)), _) from rfl, e] at this
  funext c
  have hc := congrFun this c
  simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at hc
  exact (mul_eq_zero.1 hc.symm).resolve_left hD.ne'

/-- **The bridge.** Integer rows with the same pieces as the template, all normals nonzero:
uniqueness of the template gives `Unique`. -/
theorem unique_of_rrep {N : ℕ} {ι : Type*} (K : Fin N → HRep) (e : Fin N ≃ ι) (L0 : ι → RRep)
    (hset : ∀ i, HSet (toR (K i)) = HSet (L0 (e i))) (hnz : ∀ i, ∀ p ∈ K i, p.1 ≠ 0) (i0 : ι)
    (hU : ∀ t : ι → P, Disj (place L0 t) → Convex ℝ (Union (place L0 t)) → t i0 = 0 → ∀ k, t k = 0) :
    Unique K (e.symm i0) := by
  intro t hdisj hconv ht0
  set t' : ι → P := fun k => t (e.symm k)
  have hint : ∀ k : ι, ∀ y, y ∈ interior (HSet (place L0 t' k)) → Inner (K (e.symm k)) (t (e.symm k)) 0 y := by
    intro k y hy
    rw [mem_interior_place] at hy
    rw [show L0 k = L0 (e (e.symm k)) by rw [Equiv.apply_symm_apply], ← hset] at hy
    intro p hp
    have := lt_of_mem_interior (List.mem_map_of_mem hp) (by
      intro h0; apply hnz _ p hp; funext c; have := congrFun h0 c
      simpa [zRow] using this) hy
    rw [dot_zRow] at this
    simpa [zRow] using this
  have hd : Disj (place L0 t') := by
    intro a b hab
    rw [Set.disjoint_left]
    intro y ha hb
    exact hdisj _ _ (fun h => hab (e.symm.injective h)) y ⟨hint a y ha, hint b y hb⟩
  have hun : Union (place L0 t') = Placed K t := by
    ext y
    simp only [Union, Placed, mem_iUnion, mem_place]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm k, ?_⟩
      rw [show L0 k = L0 (e (e.symm k)) by rw [Equiv.apply_symm_apply], ← hset] at hk
      have : y - t' k ∈ Kset K (e.symm k) := by rw [kset_eq]; exact hk
      simpa [Kset, Outer, dotZ_sub] using this
    · rintro ⟨i, hi⟩
      refine ⟨e i, ?_⟩
      have h1 : y - t' (e i) ∈ Kset K i := by
        simp only [t', Equiv.symm_apply_apply]
        simpa [Kset, Outer, dotZ_sub] using hi
      rw [kset_eq, hset] at h1
      exact h1
  have hz := hU t' hd (hun ▸ hconv) (by simpa [t'] using ht0)
  intro i
  simpa [t'] using hz (e i)

open Classical in
/-- Rows with a zero normal hold everywhere on a nonempty piece and can be dropped. -/
theorem hSet_filter_ne {L : RRep} (hne : (HSet L).Nonempty) :
    HSet (L.filter fun q => q.1 ≠ 0) = HSet L := by
  obtain ⟨x0, hx0⟩ := hne
  ext x
  simp only [HSet, mem_setOf_eq, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun hx q hq => ?_, fun hx q hq => hx q hq.1⟩
  by_cases h0 : q.1 = 0
  · have := hx0 q hq
    rw [h0, zero_dotProduct] at this ⊢
    exact this
  · exact hx q ⟨hq, h0⟩

open Classical in
/-- Integer rows of the pieces `L0`, after dropping zero normals. -/
def intRep {N : ℕ} {ι : Type*} (e : Fin N ≃ ι) (L0 : ι → RRep) (D : ℝ) (i : Fin N) : HRep :=
  ((L0 (e i)).filter fun q => q.1 ≠ 0).map (intRow D)

open Classical in
theorem unique_intRep {N : ℕ} {ι : Type*} (e : Fin N ≃ ι) (L0 : ι → RRep) {D : ℝ} (hD : 0 < D)
    (hI : ∀ k, ∀ q ∈ L0 k, Integral D q) (hne : ∀ k, (HSet (L0 k)).Nonempty) (i0 : ι)
    (hU : ∀ t : ι → P, Disj (place L0 t) → Convex ℝ (Union (place L0 t)) → t i0 = 0 → ∀ k, t k = 0) :
    Unique (intRep e L0 D) (e.symm i0) := by
  refine unique_of_rrep _ e L0 (fun i => ?_) (fun i p hp => ?_) i0 hU
  · rw [intRep, hSet_intRow hD (fun q hq => hI _ q (List.mem_of_mem_filter hq)), hSet_filter_ne (hne _)]
  · simp only [intRep, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨q, ⟨hq, hq0⟩, rfl⟩ := hp
    exact ne_zero_intRow hD (hI _ q hq) hq0

theorem kset_intRep {N : ℕ} {ι : Type*} (e : Fin N ≃ ι) (L0 : ι → RRep) {D : ℝ} (hD : 0 < D)
    (hI : ∀ k, ∀ q ∈ L0 k, Integral D q) (hne : ∀ k, (HSet (L0 k)).Nonempty) (i : Fin N) :
    Kset (intRep e L0 D) i = HSet (L0 (e i)) := by
  classical
  rw [kset_eq, intRep, hSet_intRow hD (fun q hq => hI _ q (List.mem_of_mem_filter hq)),
    hSet_filter_ne (hne _)]

/-- The coefficient bound of the integer rows. -/
theorem nBound_intRep {N : ℕ} {ι : Type*} (e : Fin N ≃ ι) (L0 : ι → RRep) {D : ℝ}
    (hI : ∀ k, ∀ q ∈ L0 k, Integral D q) {M0 : ℕ} (hM : ∀ k, ∀ q ∈ L0 k, ∀ c, |D * q.1 c| ≤ M0) :
    NBound (intRep e L0 D) M0 := by
  classical
  intro i p hp c
  simp only [intRep, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hp
  obtain ⟨w, hw⟩ := (hI _ q hq).1 c
  have := hM _ q hq c
  rw [hw] at this
  simp only [intRow, hw, round_intCast]
  exact_mod_cast this

end

namespace Tmpl

/-- **Uniqueness of the zero tiling in the integer form of the locking lemma.** -/
theorem OK.unique_int {τ : Tmpl} {β γ : ℝ} (h : τ.OK β γ) {D : ℝ} (hD : 0 < D)
    (hI : ∀ k, ∀ q ∈ τ.L0 k, Integral D q) :
    Unique (intRep (Fintype.equivFin (Pc τ)).symm τ.L0 D) (Fintype.equivFin (Pc τ) .base) := by
  have := unique_intRep (Fintype.equivFin (Pc τ)).symm τ.L0 hD hI h.nonempty_piece .base
    (fun t hd hU hb => unique h hd hU hb)
  simpa using this

end Tmpl

end Hull.Cham
