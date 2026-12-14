import Certificate
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull
variable {ι : Type} [Fintype ι]

/-- Each slot may repeat an endpoint, costing zero. -/
abbrev Slots (ι : Type) [Fintype ι] := Fin (Fintype.card ι ^ 2)

def FixedTest (c : Cost) (v : ι → Plane) (L : ℝ) : Prop :=
  ∃ (o : Plane) (p q : Slots ι → Plane) (d : Slots ι → ℝ),
    (∀ i, (∃ j, p i = v j) ∧ (∃ j, q i = v j) ∧ ChargeTest c o (p i) (q i) (d i)) ∧
    (∀ a b, v a ≠ v b → (∀ k, Plane.det (v b-v a) (v k-v a) ≤ 0) →
      ∃ i, v a ∈ segment ℝ (p i) (q i) ∧ v b ∈ segment ℝ (p i) (q i)) ∧
    ∑ i, d i ≤ L

lemma fixed_iff (c : Cost) (v : ι → Plane) (j : ι) (L : ℝ) :
    EdgeTest (Fintype.card ι ^ 2) c (range v) L ↔ FixedTest c v L := by
  classical
  constructor
  · rintro ⟨o,n,hn,p,q,d,h,hs,hd⟩
    let e := Fin.castLEEmb hn
    let P := Function.extend e p (fun _ => v j)
    let Q := Function.extend e q (fun _ => v j)
    let D := Function.extend e d (fun _ => 0)
    refine ⟨o,P,Q,D,?_,?_,?_⟩
    · intro i
      by_cases hi : i ∈ range e
      · obtain ⟨k,rfl⟩ := hi
        simp only [P,Q,D,e.injective.extend_apply]
        obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hc⟩ := h k
        exact ⟨⟨a,ha.symm⟩,⟨b,hb.symm⟩,hc⟩
      · have he : ¬ ∃ k, e k = i := hi
        simp only [P,Q,D,Function.extend, dif_neg he]
        refine ⟨⟨j,rfl⟩,⟨j,rfl⟩,(chargeTest_iff _ _ _ _ _).mpr ?_⟩
        cases c <;> simp [Cost.price]
    · intro a b ne ha
      obtain ⟨k,hk⟩ := hs _ (mem_range_self a) _ (mem_range_self b) ne
        (by rintro _ ⟨t,rfl⟩; exact ha t)
      exact ⟨e k,by simpa only [P,Q,e.injective.extend_apply] using hk⟩
    · rw [← Fintype.sum_of_injective e e.injective d D]
      · exact hd
      · intro i hi
        exact dif_neg (show ¬ ∃ k, e k = i from hi)
      · intro i; exact (e.injective.extend_apply _ _ i).symm
  · rintro ⟨o,p,q,d,h,hs,hd⟩
    refine ⟨o,_,le_rfl,p,q,d,?_,?_,hd⟩
    · intro i
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,hc⟩ := h i
      exact ⟨⟨a,ha.symm⟩,⟨b,hb.symm⟩,hc⟩
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne s
      exact hs a b ne fun k => s _ (mem_range_self k)

theorem finite_witness {f : Family} (r : Motion) (c : Cost) (x : Input f) :
    Yes r c x ↔ 0 ≤ x.budget ∧ ∃ m : Moves x.data, (∀ i, r.allows (m i)) ∧
      Separated (normalizeConn x.data) (rigidMotionsToPlacement (scaled x.data m)) ∧
      FixedTest c (points x.data m) x.budget := by
  classical
  rw [witness]
  refine and_congr_right fun hb => exists_congr fun m =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  let j : Index x.data := ⟨⟨0,x.data.hn⟩,0⟩
  rw [← points_range, ← fixed_iff c _ j]
  apply edge_test_iff c (finite_range _) _ (by exact_mod_cast hb)
  · letI := (finite_range (points x.data m)).fintype
    exact Nat.pow_le_pow_left (by simpa using Fintype.card_range_le (points x.data m)) _
  · rw [points_range, ← body_vertices]
    exact contains_interior _ _ (subset_convexHull ℝ _)

end Hull
#print axioms Hull.finite_witness
