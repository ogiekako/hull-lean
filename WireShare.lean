import WireCost
noncomputable section
namespace Hull.Wire

variable {S : Set ℝ} {m n : ℕ} {ι α : Type}

lemma Builds.family [Fintype ι] {T : ι → Set ℝ} (a : ∀ i, Builds S n (T i)) :
    Builds S (Fintype.card ι * n) (⋃ i, T i) := by
  classical
  have aux (s : Finset ι) : Builds S (s.card*n) (⋃ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Builds.free (Set.empty_subset S))
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
      apply ((a i).union ih).mono le_rfl
      intro x hx
      simp only [Set.mem_iUnion,Finset.mem_insert] at hx
      obtain ⟨j,hj,h⟩ := hx
      rcases hj with rfl|hj
      · exact Or.inl h
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,h⟩)
  simpa using aux Finset.univ

lemma Cost.family [Fintype ι] {f : ι → ℝ} (a : ∀ i, Cost S n (f i)) :
    Builds S (Fintype.card ι * n) (Set.range f) := by
  apply (Builds.family (T:=fun i => {f i}) a).mono le_rfl
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,rfl⟩

lemma Cost.sum [Fintype ι] {f : ι → ℝ} (a : ∀ i, Cost S n (f i)) :
    Cost S (1 + Fintype.card ι * (n+1)) (∑ i, f i) := by
  classical
  have aux (s : Finset ι) : Cost S (1 + s.card * (n+1)) (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Cost.zero (S:=S))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul]
      exact ((a i).add ih).mono (by omega)
  exact aux Finset.univ

lemma Builds.fold {β : Type} (data : α → Set ℝ) (step : α → β → α)
    (cost : ∀ a b, Builds (S ∪ data a) n (data (step a b))) (l : List β)
    {x : α} (start : Builds S m (data x)) :
    Builds S (m+l.length*n) (data (l.foldl step x)) := by
  induction l generalizing x m with
  | nil => simpa
  | cons i l ih =>
    have t := (start.then_union (cost x i)).mono le_rfl Set.subset_union_right
    rw [List.foldl_cons,List.length_cons,add_mul,one_mul]
    exact (ih t).mono (by omega) Set.Subset.rfl

lemma Builds.iterate (data : α → Set ℝ) (step : α → α)
    (cost : ∀ a, Builds (S ∪ data a) n (data (step a))) (k : ℕ)
    {x : α} (start : Builds S m (data x)) :
    Builds S (m+k*n) (data (step^[k] x)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',add_mul,one_mul,← add_assoc]
    exact (ih.then_union (cost _)).mono le_rfl Set.subset_union_right

lemma Cost.iterate (step : ℝ → ℝ)
    (cost : ∀ a, Cost (S ∪ {a}) n (step a)) (k : ℕ)
    {x : ℝ} (start : Cost S m x) : Cost S (m+k*n) (step^[k] x) :=
  Builds.iterate (fun a => {a}) step cost k start

end Hull.Wire
#print axioms Hull.Wire.Builds.fold
#print axioms Hull.Wire.Cost.iterate
