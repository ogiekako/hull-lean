import Area

open ConnLean Schoenflies Set MeasureTheory
namespace Hull
variable {K H A B : Set Plane}

theorem pocket {ι : Type} (P : SimplePolygon) (F : ι → SimplePolygon)
    (hP : P.polyRegion ⊆ H) (hd : ∀ i, Disjoint P.polyInt (F i).polyInt) :
    P.polyRegion ⊆ closure (H \ ⋃ i, (F i).polyRegion) := by
  apply closure_mono
  intro x hx
  refine ⟨hP (P.polyInt_subset_polyRegion hx), ?_⟩
  intro hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hi _ P.isOpen_polyInt hx
  exact disjoint_left.mp (hd i) hy hy'

theorem two_pockets (P : SimplePolygon) (hA : IsClosed A) (hB : IsClosed B)
    (hf : (A ∩ B).Finite) (hs : P.polyRegion ⊆ A ∪ B) :
    P.polyRegion ⊆ A ∨ P.polyRegion ⊆ B := by
  have hc := (isConnected_diff_finite P.isOpen_polyInt P.isConnected_polyInt hf).isPreconnected
  have sub : P.polyInt \ (A ∩ B) ⊆ Aᶜ ∪ Bᶜ := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun ha hb => hx.2 ⟨not_not.mp ha,hb⟩
  by_contra! bad
  obtain ⟨x,hx,ha⟩ := not_subset.mp (show ¬P.polyInt ⊆ A from fun h => bad.1 (closure_minimal h hA))
  obtain ⟨y,hy,hb⟩ := not_subset.mp (show ¬P.polyInt ⊆ B from fun h => bad.2 (closure_minimal h hB))
  obtain ⟨z,hz,h₁,h₂⟩ := hc _ _ hA.isOpen_compl hB.isOpen_compl sub
    ⟨x,⟨hx,fun h => ha h.1⟩,ha⟩ ⟨y,⟨hy,fun h => hb h.2⟩,hb⟩
  exact (hs (P.polyInt_subset_polyRegion hz.1)).elim h₁ h₂

end Hull
#print axioms Hull.two_pockets
