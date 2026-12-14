import Sweep

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull

def ChargeTest : Cost → Plane → Plane → Plane → ℝ → Prop
  | .area => fun o a b d => d = |Plane.det (a-o) (b-o)| / 2
  | .perimeter => fun _ => LengthTest

lemma chargeTest_iff (c : Cost) (o a b : Plane) (d : ℝ) :
    ChargeTest c o a b d ↔ d = c.price o a b := by
  cases c
  · exact Iff.rfl
  · exact lengthTest_iff _ _ _

/-- Every supporting pair must be covered in full. Redundant chords are allowed. -/
def EdgeTest (m : ℕ) (c : Cost) (V : Set Plane) (L : ℝ) : Prop :=
  ∃ o : Plane, ∃ n ≤ m, ∃ (p q : Fin n → Plane) (d : Fin n → ℝ),
    (∀ i, p i ∈ V ∧ q i ∈ V ∧ ChargeTest c o (p i) (q i) (d i)) ∧
    (∀ a ∈ V, ∀ b ∈ V, a ≠ b → Supports V a b →
      ∃ i, a ∈ segment ℝ (p i) (q i) ∧ b ∈ segment ℝ (p i) (q i)) ∧
    ∑ i, d i ≤ L

theorem edge_test_iff (c : Cost) {V : Set Plane} (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) {L : ℝ} (hL : 0 ≤ L) {m : ℕ} (hm : V.ncard ^ 2 ≤ m) :
    c.measure (convexHull ℝ V) ≤ ENNReal.ofReal L ↔ EdgeTest m c V L := by
  classical
  have hk := Finite.isCompact_convexHull (𝕜 := ℝ) hv
  constructor
  · intro hb
    obtain ⟨o,ho⟩ := id hn
    obtain ⟨inst,p,q,card,ends,sub⟩ := enumerate_faces hv hn
    have eq : c.measure (convexHull ℝ V) = ENNReal.ofReal (∑ i, c.price o (p i) (q i)) := by
      have dis : Pairwise (Function.onFun (AEDisjoint c.μ) (fun e : Faces V => c.sweep o e.val)) :=
        fun i j h => c.disjoint o hv ho i j (sub i j h)
      have hm (i : Faces V) : MeasurableSet (c.sweep o i.val) := by
        rw [(ends i).2.2]
        exact c.measurable o _ _
      rw [c.exact_cost o hk (convex_convexHull _ _) ho, face_union hv hn, c.union,
        measure_iUnion₀ dis (fun i => (hm i).nullMeasurableSet), tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => c.nonneg o _ _)]
      exact Finset.sum_congr rfl fun i _ => by rw [(ends i).2.2,c.segment_cost]
    let e := Fintype.equivFin (Faces V)
    refine ⟨o,_,card.trans hm,p ∘ e.symm,q ∘ e.symm,fun i => c.price o (p (e.symm i)) (q (e.symm i)),
      fun i => ⟨(ends _).1,(ends _).2.1,(chargeTest_iff _ _ _ _ _).mpr rfl⟩,?_,?_⟩
    · intro a ha b hb' ne s
      obtain ⟨E,h₁,h₂⟩ := support_face ha hb' ne s
      refine ⟨e E, ?_⟩
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, ← (ends E).2.2] using And.intro h₁ h₂
    · rw [eq, ENNReal.ofReal_le_ofReal_iff hL] at hb
      exact (Equiv.sum_comp e.symm (fun i => c.price o (p i) (q i))).trans_le hb
  · rintro ⟨o,n,_,p,q,d,h,hs,hd⟩
    let U := ⋃ i, segment ℝ (p i) (q i)
    have cover : frontier (convexHull ℝ V) ⊆ V ∪ U := by
      rw [face_union hv hn]
      apply iUnion_subset
      intro e
      obtain ⟨a,ha,b,hb,eq⟩ := e.property.endpoints hv hn
      rw [eq]
      by_cases ne : a = b
      · subst b
        simpa using (show a ∈ V ∪ U from Or.inl ha)
      have hef := e.property
      rw [eq] at hef
      have cov : ∃ i, a ∈ segment ℝ (p i) (q i) ∧ b ∈ segment ℝ (p i) (q i) := by
        rcases face_support hn hef ne with s|s
        · exact hs a ha b hb ne s
        · obtain ⟨i,hb',ha'⟩ := hs b hb a ha (Ne.symm ne) s
          exact ⟨i,ha',hb'⟩
      obtain ⟨i,ha',hb'⟩ := cov
      exact fun _ hx => Or.inr (mem_iUnion.mpr ⟨i,(convex_segment _ _).segment_subset ha' hb' hx⟩)
    have incl : c.sweep o (frontier (convexHull ℝ V)) ⊆ c.sweep o V ∪ c.sweep o U := by
      cases c
      · rintro z ⟨y,hy,hz⟩
        rcases cover hy with h|h
        · exact Or.inl ⟨y,h,hz⟩
        · exact Or.inr ⟨y,h,hz⟩
      · exact cover
    refine (c.upper o hk).trans ((measure_mono incl).trans ((measure_union_le _ _).trans ?_))
    rw [c.null o hv, zero_add]
    unfold U
    rw [c.union]
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    have eq (i) := (chargeTest_iff _ _ _ _ _).mp (h i).2.2
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hd)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (c.nonneg o _ _).trans (eq i).ge)]
    exact Finset.sum_le_sum fun i _ => by rw [c.segment_cost,eq i]

end Hull
