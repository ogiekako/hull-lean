import SquareArea

open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Cuts

variable {n : ℕ} {X : Set Plane}

def PairwiseInt (U : Fin n → Set Plane) :=
  ∀ i j, i ≠ j → Disjoint (interior (U i)) (interior (U j))

lemma head_tail (U : Fin (n+1) → Set Plane) :
    (⋃ i, U i) = U 0 ∪ ⋃ i : Fin n, U i.succ := by
  ext x
  simp only [mem_iUnion,mem_union,Fin.exists_fin_succ]

lemma pairwise_cons (U : Fin (n+1) → Set Plane) (hs : ∀ i, Solid (U i)) :
    PairwiseInt U ↔ PairwiseInt (fun i : Fin n => U i.succ) ∧
      Disjoint (interior (U 0)) (⋃ i : Fin n, U i.succ) := by
  rw [disjoint_iUnion_right]
  constructor
  · intro h
    exact ⟨fun i j hn => h _ _ (mt Fin.succ_inj.mp hn),
      fun i => ((hs _).separate (h _ _ i.succ_ne_zero)).symm⟩
  · rintro ⟨tail,first⟩ i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun ne => (ne rfl).elim
    · exact fun _ => (first _).mono_right interior_subset
    · exact fun _ => ((first _).mono_right interior_subset).symm
    · exact fun h => tail _ _ (mt Fin.succ_inj.mpr h)

lemma layout_iff (U : Fin n → Set Plane) (hs : ∀ i, Solid (U i)) :
    Layout (List.ofFn U) X ↔ ∃ f : Fin n → PlaneRigidMotion,
      PairwiseInt (fun i => (f i).apply '' U i) ∧ X = ⋃ i, (f i).apply '' U i := by
  induction n generalizing X with
  | zero =>
    rw [List.ofFn_zero]
    constructor
    · intro h
      cases h
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
    · rintro ⟨f,_,rfl⟩
      simp only [iUnion_of_empty]
      exact .nil
  | succ n ih =>
    rw [List.ofFn_succ]
    constructor
    · intro h
      cases h with
      | cons a tail dis =>
        obtain ⟨g,hg,rfl⟩ := (ih _ (fun i => hs i.succ)).mp tail
        let f : Fin (n+1) → PlaneRigidMotion := Fin.cons a g
        refine ⟨f,?_⟩
        rw [pairwise_cons _ (fun i => (hs i).move (f i)),head_tail]
        simp only [f,Fin.cons_zero,Fin.cons_succ]
        exact ⟨⟨hg,dis⟩,trivial⟩
    · rintro ⟨f,hf,rfl⟩
      rw [pairwise_cons _ (fun i => (hs i).move (f i))] at hf
      rw [head_tail]
      exact .cons (f 0) ((ih _ (fun i => hs i.succ)).mpr
        ⟨fun i => f i.succ,hf.1,rfl⟩) hf.2

def regions (d : ConnInstance) := List.ofFn (fun i => (d.pieces i).region)

lemma solid_poly (p : RatSimplePolygon) : Solid p.region := by
  unfold Solid RatSimplePolygon.region
  rw [p.toSimplePolygon.interior_polyRegion_eq]
  exact Subset.rfl

lemma regular_regions (d : ConnInstance) : Regular (regions d) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact solid_poly _

lemma input_layout (d : ConnInstance) :
    Layout (regions d) X ↔ ∃ m : Moves d, Packing d m ∧ X = unionRegion d m := by
  rw [regions,layout_iff _ (fun _ => solid_poly _)]
  have he (g : PlaneRigidMotion) (U : RatSimplePolygon) :
      interior (g.apply '' U.region) = g.apply '' U.interior := by
    rw [← show g.apply '' interior U.region = interior (g.apply '' U.region)
      from g.toHomeomorph.image_interior _,RatSimplePolygon.region,U.toSimplePolygon.interior_polyRegion_eq]
    rfl
  unfold PairwiseInt
  simp only [he]
  rfl

theorem area_input {a : Family} (x : Input a) (h : x.budget = 6) :
    Yes .rigid .area x ↔ AreaSix (regions x.data) := by
  unfold AreaSix
  simp_rw [input_layout]
  unfold Yes
  rw [h]
  norm_num [Motion.allows,Cost.measure]
  constructor
  · rintro ⟨m,pack,hv⟩
    exact ⟨_,⟨m,pack,rfl⟩,hv⟩
  · rintro ⟨_,⟨m,pack,rfl⟩,hv⟩
    exact ⟨m,pack,hv⟩

end Hull.Cuts
#print axioms Hull.Cuts.area_input
