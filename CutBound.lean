import IntegerCut
open ConnLean Matrix
noncomputable section
namespace Hull.Difference

def sizeOfCut (D : ℕ) (r : Row) :=
  let (_,_,a,b,c) := r
  (cutRhs D a b c).natAbs + (cutX a b c).natAbs + (cutX b a c).natAbs

def height (n D T : ℕ) (l : List Row) :=
  2 + (l.length + 4*n) + (2*n + 1) + T + (l.map (sizeOfCut D)).sum

variable {n : ℕ}

lemma diff_bound (a : ℕ × ℕ) (k : Fin 2) (j : Axis n) : (diff a k j).natAbs ≤ 1 := by
  unfold diff pick
  split_ifs <;> decide

lemma cut_bound (D : ℕ) (r : Row) (j : Option (Axis n)) :
    (inequality D r j).natAbs ≤ sizeOfCut D r := by
  rcases r with ⟨u,v,a,b,c⟩
  cases j with
  | none => simp [inequality,sizeOfCut]; omega
  | some j =>
    simp only [inequality,sizeOfCut]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul]
    have e (k) (z : ℕ) : z * (diff (u,v) k j).natAbs ≤ z :=
      (Nat.mul_le_mul_left z (diff_bound _ _ _)).trans (Nat.mul_one z).le
    exact Nat.add_le_add ((e _ _).trans (Nat.le_add_left _ _)) (e _ _)

lemma bounds (n D T : ℕ) (l : List Row) :
    Hoffman.Bounds (system n D T l) (height n D T l) where
  one := by unfold height; omega
  rows := by simp [TestId,Axis,height]; omega
  cols := by simp [Axis,height]; omega
  entry i j := by
    have b : (system n D T l i j).natAbs ≤ height n D T l := by
      rcases i with i | ⟨s,k⟩
      · have e : sizeOfCut D (l.get i) ≤ (l.map (sizeOfCut D)).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (l.get_mem i))
        exact (cut_bound D (l.get i) j).trans (e.trans (Nat.le_add_left _ _))
      cases j with
      | none => simp [system,boxRow,height]; omega
      | some j =>
        simp only [system,of_apply,Sum.elim_inr,boxRow,height]
        split_ifs <;> simp <;> omega
    simp only [Hoffman.real,Matrix.map_apply,Int.coe_castRingHom]
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast b

end Hull.Difference
#print axioms Hull.Difference.bounds
