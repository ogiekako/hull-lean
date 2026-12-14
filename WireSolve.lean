import WireShare
import RestrictedSolve
open scoped Classical
noncomputable section
namespace Hull.Wire
open Newton

variable {ι : Type} [Fintype ι] {S : Set ℝ} {n : ℕ} {H : Form ι} {g : Force ι}

def entries (f : Frame ι) := Set.range f.d ∪ ⋃ i, Set.range (f.v i)
def frameSize (m c : ℕ) := m*c + m*(m*c)
def solveSize (m n : ℕ) := frameSize m 1 + m * frameSize m (3*n+4)

lemma frame_cost {f : Frame ι} (a : ∀ i, Cost S n (f.d i))
    (b : ∀ i j, Cost S n (f.v i j)) : Builds S (frameSize (Fintype.card ι) n) (entries f) :=
  (Cost.family a).union (Builds.family fun i => Cost.family (b i))

lemma initial_cost : Builds S (frameSize (Fintype.card ι) 1) (entries (initial ι)) := by
  refine frame_cost (fun _ => Cost.zero) ?_
  intro i j
  by_cases e : j = i
  · subst j; simpa [initial,axis] using (Cost.one (S:=S))
  simpa [initial,axis,e] using (Cost.zero (S:=S))

structure SystemCost (S : Set ℝ) (n : ℕ) (H : Form ι) (g : Force ι) : Prop where
  form : ∀ T, S ⊆ T → ∀ a b, Set.range a ⊆ T → Set.range b ⊆ T → Cost T n (H a b)
  force : ∀ T, S ⊆ T → ∀ a, Set.range a ⊆ T → Cost T n (g a)

lemma SystemCost.step (a : SystemCost S n H g) (f : Frame ι) (i : ι) :
    Builds (S ∪ entries f) (frameSize (Fintype.card ι) (3*n+4)) (entries (eliminate H g f i)) := by
  let T := S ∪ entries f
  have sub : S ⊆ T := Set.subset_union_left
  have d : Set.range f.d ⊆ T := Set.subset_union_left.trans Set.subset_union_right
  have v (j) : Set.range (f.v j) ⊆ T :=
    (Set.subset_iUnion (fun k => Set.range (f.v k)) j).trans
      (Set.subset_union_right.trans Set.subset_union_right)
  have c (j) (k) : Cost T 0 (f.v j k) := Cost.free (v j ⟨k,rfl⟩)
  have h := a.form T sub (f.v i) (f.v i) (v i) (v i)
  have e := ((a.form T sub f.d (f.v i) d (v i)).add (a.force T sub _ (v i))).div h
  apply frame_cost
  · intro j
    have u : Cost T 0 (f.d j) := Cost.free (d ⟨j,rfl⟩)
    exact (u.sub (e.mul (c i j))).mono (by omega)
  intro j k
  have t := (a.form T sub (f.v j) (f.v i) (v j) (v i)).div h
  exact ((c j k).sub (t.mul (c i k))).mono (by omega)

lemma SystemCost.solve (a : SystemCost S n H g) (s : Finset ι) :
    Builds S (solveSize (Fintype.card ι) n) (Set.range (Newton.solve H g s)) := by
  apply (Builds.fold entries (eliminate H g) a.step s.toList initial_cost).mono _
    Set.subset_union_left
  rw [Finset.length_toList,solveSize]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_univ _)) _

end Hull.Wire
#print axioms Hull.Wire.SystemCost.solve
