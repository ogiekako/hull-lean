import CircuitPhase
open ConnLean Set
noncomputable section
namespace Hull.Tensor

/-- A shared result stays available for every later operation. -/
inductive Steps (S : Set ℂ) : ℕ → Set ℂ → Prop where
  | start : Steps S 0 S
  | save {n T k x} : Steps S n T → Builds T k x → Steps S (n+k) (insert x T)

variable {S T U : Set ℂ} {n k m j : ℕ}

lemma Builds.mono {x} (h : Builds S n x) (le : S ⊆ T) : Builds T n x := by
  induction h with
  | leaf hx => exact .leaf (le hx)
  | zero => exact .zero
  | seed => exact .seed
  | conj _ ih => exact ih.conj
  | auxDir ha _ ih => exact .auxDir ha ih
  | productDir ha hb _ _ ih ik => exact .productDir ha hb ih ik
  | pad _ h ih => exact ih.pad h

lemma Steps.subset (h : Steps S n T) : S ⊆ T := by
  induction h with
  | start => exact Subset.rfl
  | save _ _ ih => exact ih.trans (subset_insert _ _)

lemma Steps.trans (h : Steps S n T) (ht : Steps T k U) : Steps S (n+k) U := by
  induction ht with
  | start => exact h
  | save _ b ih => rw [← Nat.add_assoc]; exact ih.save b

lemma store_all {ι : Type} (s : Finset ι) (v : ι → ℂ)
    (h : ∀ i ∈ s, Builds S k (v i)) :
    ∃ U, Steps S (s.card*k) U ∧ ∀ i ∈ s, v i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simp; exact .start,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,t,p⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine ⟨_,t.save ((h i (Finset.mem_insert_self _ _)).mono t.subset),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (p j hj)

lemma scales (S : Set ℂ) (n : ℕ) :
    ∃ T, Steps S (n*12) T ∧ ∀ i ≤ n, z (scale i) ∈ T := by
  induction n with
  | zero =>
    refine ⟨_,(Steps.start (S := S)).save Builds.seed,?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact mem_insert _ _
  | succ n ih =>
    obtain ⟨T,h,p⟩ := ih
    rw [Nat.succ_mul]
    refine ⟨_,h.save (scale_cost n (p n le_rfl)),?_⟩
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (p i (by omega))

def cost (C : SLP) (m j : ℕ) := (warmup m+m)*12 + j*(C.numGates*18)

def supplied (m : ℕ) (S : Set ℂ) := ∀ i ≤ m, z (unitAt m i) ∈ S

lemma layers (C : SLP) (S : Set ℂ) (hj : j ≤ m) :
    ∃ T, Steps S (cost C m j) T ∧ supplied m T ∧
      ∀ k : Fin C.numGates, k.val < j → z (wire C m j k) ∈ T := by
  induction j with
  | zero =>
    obtain ⟨T,h,p⟩ := scales S (warmup m+m)
    refine ⟨T,by simpa [cost] using h,fun i hi => p _ (Nat.add_le_add_left hi _),by simp⟩
  | succ j ih =>
    have le : j ≤ m := by omega
    obtain ⟨T,h,p,v⟩ := ih le
    let next (k : Fin C.numGates) := if k.val < j+1 then z (wire C m (j+1) k) else z 0
    have one (k : Fin C.numGates) : Builds T 18 (next k) := by
      unfold next
      split
      next hk =>
        have prev (i : Fin k.val) :=
          v (⟨i.val,lt_trans i.isLt k.isLt⟩ : Fin C.numGates) (by simp; omega)
        have val (i : Fin k.val) :=
          wire_valid C le (⟨i.val,lt_trans i.isLt k.isLt⟩ : Fin C.numGates) (by simp; omega)
        rw [wire]
        dsimp only
        cases C.gates k with
        | zero => exact Builds.zero.pad (by decide)
        | one => exact (Builds.leaf (p _ hj)).pad (by decide)
        | add i l => exact computed_gate le .add (val i) (val l) (prev i) (prev l) (p _ le)
        | sub i l => exact computed_gate le .sub (val i) (val l) (prev i) (prev l) (p _ le)
        | mul i l => exact computed_gate le .mul (val i) (val l) (prev i) (prev l) (p _ le)
      exact Builds.zero.pad (by decide)
    obtain ⟨U,g,u⟩ := store_all Finset.univ next (fun i _ => one i)
    rw [Finset.card_univ,Fintype.card_fin] at g
    refine ⟨U,?_,fun i hi => g.subset (p i hi),fun k hk => ?_⟩
    · simpa only [cost,Nat.succ_mul,Nat.add_assoc] using h.trans g
    · simpa only [next,if_pos hk] using u k (Finset.mem_univ _)

def groupBound (n : ℕ) := 18*n^2+36*n+144

theorem phase_computed (C : SLP) (b : Bool) (S : Set ℂ) :
    ∃ T, Steps S (groupBound C.numGates) T ∧ z (phase C b) ∈ T := by
  let j := C.numGates
  let m := j+2
  have le : j ≤ m := by omega
  have lt : j+1 ≤ m := by omega
  obtain ⟨T,h,p,v⟩ := layers C S le
  have a := wire_valid C le C.output C.output.isLt
  have u := v C.output C.output.isLt
  have d := computed_gate le .add a a u u (p j le)
  have hd := gate le .add a a
  have ho : Valid m (j+1) 1 (unitAt m (j+1)) := valid_bit true
  have e : groupBound C.numGates = cost C m j+18+18 := by
    unfold groupBound cost warmup m j; ring
  rw [e]
  have t := h.save d
  have s := mem_insert_of_mem (z (Op.run (unitAt m j) .add (wire C m j C.output)
    (wire C m j C.output))) (p _ lt)
  cases b
  · exact ⟨_,t.save (computed_gate lt .sub ho hd s (mem_insert _ _) s),mem_insert _ _⟩
  · exact ⟨_,t.save (computed_gate lt .sub hd ho (mem_insert _ _) s s),mem_insert _ _⟩

theorem schedule {ι : Type} (s : Finset ι) (q : ι → SLP × Bool) (S : Set ℂ) :
    ∃ T, Steps S (∑ i ∈ s, groupBound (q i).1.numGates) T ∧
      ∀ i ∈ s, z (phase (q i).1 (q i).2) ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simp; exact .start,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T,h,p⟩ := ih
    obtain ⟨U,t,u⟩ := phase_computed (q i).1 (q i).2 T
    rw [Finset.sum_insert hi,Nat.add_comm]
    refine ⟨U,h.trans t,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact u
    exact t.subset (p j hj)

end Hull.Tensor
#print axioms Hull.Tensor.schedule
