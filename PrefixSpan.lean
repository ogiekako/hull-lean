import Chain
open Set
noncomputable section
namespace Hull.Tensor

variable {n k cap : ℕ} (p : Fin n → Block)

def before (r : ℕ) : Span := {x | ∃ j : Fin n, j.val < r ∧ x ∈ range (p j).y}
def Ordered (cap : ℕ) := ∀ j, (p j).ready (before p j.val) cap

lemma extend_before (b : Block) {r s : ℕ} (h : r ≤ s) :
    before p r ≤ before (Fin.snoc p b) s := by
  rintro x ⟨j,hj,hx⟩
  refine ⟨j.castSucc,hj.trans_le h,?_⟩
  rw [Fin.snoc_castSucc]; exact hx

lemma ordered_push (b : Block) (h : Ordered p cap) (hb : b.ready (before p n) cap) :
    Ordered (Fin.snoc p b) cap := by
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact fun i => (hb i).mono (extend_before p b le_rfl)
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact fun i => (h j i).mono (extend_before p b le_rfl)

lemma Chain.flatten {W : Span} (h : Chain cap ∅ k W) :
    ∃ m ≤ k, ∃ p : Fin m → Block, Ordered p cap ∧ W ≤ before p m := by
  induction h with
  | start =>
    refine ⟨0,le_rfl,Fin.elim0,fun i => Fin.elim0 i,?_⟩
    exact Set.empty_subset _
  | pad _ h ih =>
    obtain ⟨m,hm,p,hp,u⟩ := ih
    exact ⟨m,hm.trans h,p,hp,u⟩
  | push b _ r ih =>
    obtain ⟨m,hm,p,hp,u⟩ := ih
    refine ⟨m+1,Nat.succ_le_succ hm,Fin.snoc p b,
      ordered_push p b hp (fun i => (r i).mono u),Set.union_subset (u.trans (extend_before p b (by omega))) ?_⟩
    intro x hx
    refine ⟨Fin.last m,by simp,?_⟩
    rw [Fin.snoc_last]; exact hx

end Hull.Tensor
#print axioms Hull.Tensor.Chain.flatten
