import Cham.Seams

/-!
# Gluing pieces along a unique mate

In the uniqueness lemma of the manuscript, an oblique edge of an anchor or a top triangle has a
single possible opposite edge, of the same length, in the whole set of pieces. If the edge is
inside the union, it must lie on that mate, so the two pieces move together. This file provides
the general statement and the local facts it needs: translated half-plane representations, facet
points of a half-plane representation, and interior points of a convex polygon.
-/

namespace Hull.Cham

open Set Matrix Filter Topology

noncomputable section

/-- Translate a half-plane representation by `v`. -/
def RRep.shift (L : RRep) (v : P) : RRep := L.map fun q => (q.1, q.2 + q.1 ⬝ᵥ v)

theorem hSet_shift (L : RRep) (v : P) : HSet (L.shift v) = Shift (HSet L) v := by
  ext y
  constructor
  · intro h q hq
    have := h _ (List.mem_map.2 ⟨q, hq, rfl⟩)
    show q.1 ⬝ᵥ (y - v) ≤ q.2
    rw [dotProduct_sub]
    linarith
  · intro h q' hq'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    have := h q hq
    rw [show y - v = y + -v by abel, dotProduct_add, dotProduct_neg] at this
    simp only
    linarith

theorem mem_shift_iff {L : RRep} {v : P} {q' : P × ℝ} :
    q' ∈ L.shift v ↔ ∃ q ∈ L, q' = (q.1, q.2 + q.1 ⬝ᵥ v) := by
  simp only [RRep.shift, List.mem_map]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩, fun ⟨q, hq, e⟩ => ⟨q, hq, e.symm⟩⟩

/-- A point where one constraint is active and the others are strict is on a facet. -/
theorem onFacet_of_strict {ι : Type*} (L : ι → RRep) {a : ι} {q₀ : P × ℝ} (hq₀ : q₀ ∈ L a)
    (hn : q₀.1 ≠ 0) {x : P} (hx : q₀.1 ⬝ᵥ x = q₀.2)
    (hstrict : ∀ q ∈ L a, q = q₀ ∨ q.1 ⬝ᵥ x < q.2) : OnFacet L a x q₀.1 := by
  refine ⟨hn, fun y hy => ?_, ?_⟩
  · have := hy q₀ hq₀
    rw [dotProduct_sub]
    linarith
  · have hev : ∀ᶠ y in 𝓝 x, ∀ q ∈ L a, q.1 ⬝ᵥ x < q.2 → q.1 ⬝ᵥ y < q.2 := by
      refine (List.finite_toSet (L a)).eventually_all.2 fun q _ => ?_
      by_cases hq : q.1 ⬝ᵥ x < q.2
      · filter_upwards [((by fun_prop : Continuous fun y : P => q.1 ⬝ᵥ y).tendsto _).eventually
          (gt_mem_nhds hq)] with y hy _ using hy
      · exact Eventually.of_forall fun y h' => absurd h' hq
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun y hy hny q hq => ?_⟩
    rcases hstrict q hq with rfl | hlt
    · rw [dotProduct_sub] at hny
      linarith
    · exact (hball (by rwa [dist_eq_norm]) q hq hlt).le

/-- If a half-disk lies on one side of a line through its center, the line is its diameter. -/
theorem half_disk_normal {x n m : P} {δ : ℝ} (hδ : 0 < δ) (hn : n ≠ 0)
    (h : ∀ y, ‖y - x‖ < δ → n ⬝ᵥ (y - x) < 0 → m ⬝ᵥ (y - x) ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ m = c • n := by
  have hnn := dot_self_pos hn
  set p := perp n
  have hp : n ⬝ᵥ p = 0 := dot_perp n
  have hmp : m ⬝ᵥ p = 0 := by
    by_contra hne
    set σ := δ / (4 * (‖p‖ + 1))
    have hσ : 0 < σ := by positivity
    set s := if 0 < m ⬝ᵥ p then σ else -σ
    have hs : s * (m ⬝ᵥ p) = σ * |m ⬝ᵥ p| := by
      simp only [s]
      split_ifs with hpos
      · rw [abs_of_pos hpos]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hpos) hne)]; ring
    have hsabs : |s| = σ := by simp only [s]; split_ifs <;> simp [abs_of_pos hσ]
    have hmp' : 0 < |m ⬝ᵥ p| := abs_pos.2 hne
    set ε := min (δ / (4 * (‖n‖ + 1))) (σ * |m ⬝ᵥ p| / (2 * (|m ⬝ᵥ n| + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hy := h (x + s • p - ε • n) (by
      rw [show x + s • p - ε • n - x = s • p - ε • n by abel]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hsabs, abs_of_pos hε]
      have h1 : σ * ‖p‖ < δ / 4 := by
        simp only [σ]
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg p]
      have h2 : ε * ‖n‖ < δ / 4 := by
        have : ε ≤ δ / (4 * (‖n‖ + 1)) := min_le_left _ _
        calc ε * ‖n‖ ≤ δ / (4 * (‖n‖ + 1)) * ‖n‖ := by gcongr
          _ < δ / 4 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [norm_nonneg n]
      linarith) (by
      rw [show x + s • p - ε • n - x = s • p - ε • n by abel, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, hp]
      nlinarith)
    rw [show x + s • p - ε • n - x = s • p - ε • n by abel, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hs] at hy
    have h3 : ε * (m ⬝ᵥ n) ≤ ε * |m ⬝ᵥ n| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
    have h4 : ε * |m ⬝ᵥ n| ≤ σ * |m ⬝ᵥ p| / 2 := by
      have : ε ≤ σ * |m ⬝ᵥ p| / (2 * (|m ⬝ᵥ n| + 1)) := min_le_right _ _
      calc ε * |m ⬝ᵥ n| ≤ σ * |m ⬝ᵥ p| / (2 * (|m ⬝ᵥ n| + 1)) * |m ⬝ᵥ n| := by gcongr
        _ ≤ σ * |m ⬝ᵥ p| / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg (m ⬝ᵥ n), mul_pos hσ hmp']
    nlinarith [mul_pos hσ hmp']
  have he := parallel_of_perp (perp_ne hn) hn hmp hp
  refine ⟨_, ?_, he⟩
  by_contra hc
  push Not at hc
  set ε := δ / (2 * (‖n‖ + 1))
  have hε : 0 < ε := by positivity
  have hy := h (x - ε • n) (by
    rw [show x - ε • n - x = -(ε • n) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    simp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg n]) (by
    rw [show x - ε • n - x = -(ε • n) by abel, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    nlinarith)
  rw [show x - ε • n - x = -(ε • n) by abel, dotProduct_neg, dotProduct_smul, smul_eq_mul, he,
    smul_dotProduct, smul_eq_mul] at hy
  nlinarith [mul_pos hε hnn]

/-- A point of a convex polygon where a half-disk fits, along a direction that is not an outward
normal of the polygon, is interior. -/
theorem interior_of_halfDisk {LB : RRep} {x n : P} {δ : ℝ} (hδ : 0 < δ) (hn : n ≠ 0)
    (hx : x ∈ HSet LB) (hD : ∀ y, ‖y - x‖ < δ → n ⬝ᵥ (y - x) < 0 → y ∈ HSet LB)
    (hno : ∀ q ∈ LB, ∀ c : ℝ, 0 < c → q.1 ≠ c • n) : x ∈ interior (HSet LB) := by
  have hq : ∀ q ∈ LB, q.1 ≠ 0 → q.1 ⬝ᵥ x < q.2 := by
    intro q hq hq0
    by_contra hge
    have he : q.1 ⬝ᵥ x = q.2 := le_antisymm (hx q hq) (not_lt.1 hge)
    obtain ⟨c, hc, hcn⟩ := half_disk_normal hδ hn (m := q.1) fun y hy hny => by
      have := hD y hy hny q hq
      rw [dotProduct_sub]
      linarith
    rcases hc.lt_or_eq with hc | hc
    · exact hno q hq c hc hcn
    · exact hq0 (by rw [hcn, ← hc, zero_smul])
  set O : Set P := {y | ∀ q ∈ LB, q.1 ≠ 0 → q.1 ⬝ᵥ y < q.2}
  have hO : IsOpen O := by
    simp only [O, setOf_forall]
    exact (List.finite_toSet LB).isOpen_biInter fun q _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hOsub : O ⊆ HSet LB := by
    intro y hy q hq
    by_cases h0 : q.1 = 0
    · have := hx q hq
      rw [h0, zero_dotProduct] at this ⊢
      exact this
    · exact (hy q hq h0).le
  exact interior_maximal hOsub hO hq

/-- A nonempty bounded set is not mapped into itself by a nonzero translation. -/
theorem eq_zero_of_shift_subset {S : Set P} (hb : Bornology.IsBounded S) (hne : S.Nonempty)
    {v : P} (h : ∀ y ∈ S, y + v ∈ S) : v = 0 := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hk : ∀ k : ℕ, y + (k : ℝ) • v ∈ S := by
    intro k
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have := h _ ih
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      exact this
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨k, hk'⟩ := exists_nat_gt ((R + ‖y‖) / ‖v‖)
  have h1 := hR _ (hk k)
  have h2 : (k : ℝ) * ‖v‖ ≤ ‖y + (k : ℝ) • v‖ + ‖y‖ := by
    have := norm_sub_le (y + (k : ℝ) • v) y
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)] at this
    linarith
  rw [div_lt_iff₀ hvpos] at hk'
  linarith

theorem isCompact_segment' (p q : P) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- **Gluing.** A facet of piece `a` whose normal is opposite to exactly one constraint `qc` of
the other pieces, with the facet of `c` along `qc` contained in the facet of `a`, forces `a` and
`c` to move together as soon as the facet lies inside the union. -/
theorem glue {ι : Type*} [Finite ι] {L0 : ι → RRep} {t : ι → P}
    (hd : Disj fun k => (L0 k).shift (t k))
    {a c : ι} {qa qc : P × ℝ} (hqa : qa ∈ L0 a) (hna : qa.1 ≠ 0)
    {p1 p2 : P} (hp1 : p1 ∈ HSet (L0 a)) (hp2 : p2 ∈ HSet (L0 a))
    (ha1 : qa.1 ⬝ᵥ p1 = qa.2) (ha2 : qa.1 ⬝ᵥ p2 = qa.2)
    (hstrict : ∀ q ∈ L0 a, q = qa ∨ q.1 ⬝ᵥ p1 < q.2 ∨ q.1 ⬝ᵥ p2 < q.2)
    (huniq : ∀ k, k ≠ a → ∀ q ∈ L0 k, ∀ μ : ℝ, 0 < μ → q.1 = (-μ) • qa.1 → k = c ∧ q = qc)
    (hmate : ∀ y ∈ HSet (L0 c), qc.1 ⬝ᵥ y = qc.2 → y ∈ segment ℝ p1 p2)
    (hint : ∀ x ∈ openSegment ℝ p1 p2, ∃ δ > 0, ∀ y, ‖y - (x + t a)‖ < δ →
      y ∈ Union fun k => (L0 k).shift (t k)) :
    t a = t c := by
  set L : ι → RRep := fun k => (L0 k).shift (t k)
  have key : ∀ x ∈ openSegment ℝ p1 p2, x + (t a - t c) ∈ segment ℝ p1 p2 := by
    intro x hx
    obtain ⟨u, s, hu, hs, hus, rfl⟩ := hx
    set x := u • p1 + s • p2
    -- the facet point in the placed piece
    set q₀ : P × ℝ := (qa.1, qa.2 + qa.1 ⬝ᵥ t a)
    have hq₀ : q₀ ∈ L a := mem_shift_iff.2 ⟨qa, hqa, rfl⟩
    have hdot : ∀ q : P × ℝ, q.1 ⬝ᵥ x = u * (q.1 ⬝ᵥ p1) + s * (q.1 ⬝ᵥ p2) := fun q => by
      simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hf : OnFacet L a (x + t a) q₀.1 := by
      refine onFacet_of_strict L hq₀ hna ?_ ?_
      · simp only [q₀, dotProduct_add, hdot, ha1, ha2]
        rw [← add_mul, hus, one_mul]
      · intro q' hq'
        obtain ⟨q, hq, rfl⟩ := mem_shift_iff.1 hq'
        rcases hstrict q hq with rfl | h1 | h1
        · exact Or.inl rfl
        · right
          simp only [dotProduct_add, hdot]
          have := hp2 q hq
          have e1 := mul_lt_mul_of_pos_left h1 hu
          have e2 := mul_le_mul_of_nonneg_left this hs.le
          have e3 : u * q.2 + s * q.2 = q.2 := by rw [← add_mul, hus, one_mul]
          linarith
        · right
          simp only [dotProduct_add, hdot]
          have := hp1 q hq
          have e1 := mul_lt_mul_of_pos_left h1 hs
          have e2 := mul_le_mul_of_nonneg_left this hu.le
          have e3 : u * q.2 + s * q.2 = q.2 := by rw [← add_mul, hus, one_mul]
          linarith
    obtain ⟨δ, hδ, hcov⟩ := hint x ⟨u, s, hu, hs, hus, rfl⟩
    have hmem := on_mate (L := L) (c := c) (qc := (qc.1, qc.2 + qc.1 ⬝ᵥ t c)) hd hf
      (fun k hk q' hq' μ hμ he => by
        obtain ⟨q, hq, rfl⟩ := mem_shift_iff.1 hq'
        obtain ⟨rfl, rfl⟩ := huniq k hk q hq μ hμ he
        exact ⟨rfl, rfl⟩) hδ hcov
    obtain ⟨h1, h2⟩ := hmem
    have h1' : x + t a ∈ Shift (HSet (L0 c)) (t c) := by
      have := h1
      simp only [L] at this
      rwa [hSet_shift] at this
    have e : x + (t a - t c) = x + t a - t c := by abel
    rw [e]
    refine hmate _ h1' ?_
    simp only at h2
    rw [dotProduct_sub]
    linarith
  have hseg : ∀ x ∈ segment ℝ p1 p2, x + (t a - t c) ∈ segment ℝ p1 p2 := by
    have hcl : segment ℝ p1 p2 ⊆ closure (openSegment ℝ p1 p2) :=
      segment_subset_closure_openSegment
    have hsub : closure (openSegment ℝ p1 p2) ⊆ (fun x => x + (t a - t c)) ⁻¹' segment ℝ p1 p2 :=
      closure_minimal key ((isCompact_segment' p1 p2).isClosed.preimage (by fun_prop))
    exact fun x hx => hsub (hcl hx)
  have := eq_zero_of_shift_subset (isCompact_segment' p1 p2).isBounded ⟨p1, left_mem_segment ℝ p1 p2⟩ hseg
  exact sub_eq_zero.1 this

end

end Hull.Cham

#print axioms Hull.Cham.glue
