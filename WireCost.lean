import Hull
noncomputable section
namespace Hull.Wire

/-- Values already available for reuse. Division is total. A zero
    denominator can be replaced by a constant zero in a witness. -/
inductive Gate (S : Set ℝ) : ℝ → Prop where
  | zero : Gate S 0
  | one : Gate S 1
  | add {x y} : x ∈ S → y ∈ S → Gate S (x+y)
  | sub {x y} : x ∈ S → y ∈ S → Gate S (x-y)
  | mul {x y} : x ∈ S → y ∈ S → Gate S (x*y)
  | div {x y} : x ∈ S → y ∈ S → Gate S (x/y)

inductive Path (S : Set ℝ) : ℕ → Set ℝ → Prop where
  | nil : Path S 0 S
  | step {n T x} : Path S n T → Gate T x → Path S (n+1) (insert x T)

def Builds (S : Set ℝ) (n : ℕ) (T : Set ℝ) :=
  ∃ k ≤ n, ∃ U, Path S k U ∧ T ⊆ U

def Cost (S : Set ℝ) (n : ℕ) (x : ℝ) := Builds S n {x}

variable {S T U V : Set ℝ} {m n : ℕ} {x y : ℝ}

lemma Gate.mono (g : Gate S x) (h : S ⊆ T) : Gate T x := by
  cases g with
  | zero => exact .zero
  | one => exact .one
  | add a b => exact .add (h a) (h b)
  | sub a b => exact .sub (h a) (h b)
  | mul a b => exact .mul (h a) (h b)
  | div a b => exact .div (h a) (h b)

lemma Path.subset (p : Path S n T) : S ⊆ T := by
  induction p with
  | nil => exact Set.Subset.rfl
  | step _ _ ih => exact ih.trans (Set.subset_insert ..)

lemma Path.append (p : Path S n T) (q : Path U m V) (h : U ⊆ T) :
    ∃ W, Path S (n+m) W ∧ V ⊆ W := by
  induction q with
  | nil => exact ⟨_,p,h⟩
  | step _ g ih =>
    obtain ⟨W,r,l⟩ := ih
    exact ⟨_,r.step (g.mono l),Set.insert_subset_insert l⟩

lemma Builds.mono (a : Builds S n T) (hn : n ≤ m) (h : U ⊆ T) : Builds S m U := by
  obtain ⟨k,hk,W,p,u⟩ := a
  exact ⟨k,hk.trans hn,W,p,h.trans u⟩

lemma Builds.then_union (a : Builds S n T) (b : Builds (S ∪ T) m U) :
    Builds S (n+m) (T ∪ U) := by
  obtain ⟨i,hi,A,p,t⟩ := a
  obtain ⟨j,hj,B,q,u⟩ := b
  obtain ⟨W,r,l⟩ := p.append q (Set.union_subset p.subset t)
  exact ⟨_,Nat.add_le_add hi hj,W,r,(Set.union_subset
    (((Set.subset_union_right.trans q.subset).trans l)) (u.trans l))⟩

lemma Builds.extend (a : Builds S n T) (h : S ⊆ U) : Builds U n T := by
  obtain ⟨i,hi,A,p,t⟩ := a
  obtain ⟨W,r,l⟩ := (Path.nil (S:=U)).append p h
  exact ⟨_,by simpa,W,r,t.trans l⟩

lemma Builds.union (a : Builds S n T) (b : Builds S m U) : Builds S (n+m) (T ∪ U) :=
  a.then_union (b.extend Set.subset_union_left)

lemma Builds.chain (a : Builds S n T) (b : Builds T m U) : Builds S (n+m) U :=
  (a.then_union (b.extend Set.subset_union_right)).mono le_rfl Set.subset_union_right

lemma Builds.free (h : T ⊆ S) : Builds S 0 T := ⟨_,le_rfl,_,.nil,h⟩

lemma Gate.cost (g : Gate S x) : Cost S 1 x :=
  ⟨_,le_rfl,_,Path.nil.step g,Set.singleton_subset_iff.mpr (Set.mem_insert ..)⟩

namespace Cost

lemma free (h : x ∈ S) : Cost S 0 x := Builds.free (Set.singleton_subset_iff.mpr h)
lemma zero : Cost S 1 0 := Gate.zero.cost
lemma one : Cost S 1 1 := Gate.one.cost
lemma mono (a : Cost S n x) (h : n ≤ m) : Cost S m x := Builds.mono a h Set.Subset.rfl
lemma extend (a : Cost S n x) (h : S ⊆ T) : Cost T n x := Builds.extend a h

lemma binary {z : ℝ} (a : Cost S n x) (b : Cost S m y)
    (g : ∀ {U : Set ℝ}, x ∈ U → y ∈ U → Gate U z) : Cost S (n+m+1) z :=
  (Builds.union a b).chain (g (by simp) (by simp)).cost

lemma add (a : Cost S n x) (b : Cost S m y) : Cost S (n+m+1) (x+y) :=
  a.binary b Gate.add
lemma sub (a : Cost S n x) (b : Cost S m y) : Cost S (n+m+1) (x-y) :=
  a.binary b Gate.sub
lemma mul (a : Cost S n x) (b : Cost S m y) : Cost S (n+m+1) (x*y) :=
  a.binary b Gate.mul
lemma div (a : Cost S n x) (b : Cost S m y) : Cost S (n+m+1) (x/y) :=
  a.binary b Gate.div
lemma sq (a : Cost S n x) : Cost S (n+1) (x^2) := by
  rw [pow_two]
  exact Builds.chain a (Gate.mul (Set.mem_singleton x) (Set.mem_singleton x)).cost

end Cost
end Hull.Wire
#print axioms Hull.Wire.Builds.then_union
