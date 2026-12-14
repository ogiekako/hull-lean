import PointMatrixTM
import CircuitLower
open ConnLean
noncomputable section
namespace Hull.Difference.Joined

variable (d : Joined) {q : ℕ} (e : Fin q ≃ Id d)

def packed : IntCBP :=
  ⟨q,q,fun i j => Hoffman.cell (A d) (B d) (P d) (e i) (e j),
    fun i => Hoffman.right (A d) (S d) (S d^3) (P d) (e i),cap d⟩

lemma packed_eq : packed d e = Difference.compile d.1 d.2.1 d.2.2.1 d.2.2.2 e := by
  have m : Fintype.card (TestId d.1 d.2.1.length) = rows d := by
    simp [TestId,Axis,rows]; ring
  have n : Fintype.card (Axis d.1) = cols d := by simp [Axis,cols,Nat.mul_comm]
  simp only [Difference.compile,Hoffman.produce,m,n,Fintype.card_fin]
  rfl

lemma bits_eq (h : List.ofFn (fun i => label (e i)) = keys d) :
    bits d = (packed d e).code := by
  have mat : matrix d = List.ofFn (fun i => List.ofFn ((packed d e).mat i)) := by
    simp only [matrix,← h,List.map_ofFn,Function.comp_def,item_eq,packed]
  have vec : vector d = List.ofFn (packed d e).rhs := by
    simp only [vector,← h,List.map_ofFn,Function.comp_def,right_eq,packed]
  rw [bits,mat,vec,← h,List.length_ofFn,Tensor.Local.encode_rows]
  rfl

def guarded := if 0 ≤ d.2.2.2 then bits d else impossibleCBP.code

lemma spec : ∃ p : IntCBP, guarded d = p.code ∧ (valid d ↔ p.yes) := by
  by_cases h : 0 ≤ d.2.2.2
  · obtain ⟨q,f,hf⟩ := listed d
    refine ⟨packed d f,by rw [guarded,if_pos h,bits_eq d f hf],?_⟩
    rw [packed_eq,compile_iff h,valid,and_iff_right h]
  exact ⟨impossibleCBP,by rw [guarded,if_neg h],by simp [valid,h,impossibleCBP_no]⟩

lemma guardedTM : PolyTM encJoined id guarded := by
  have c := PolyTM.comp₂ (PolyTM.const _ encRat 0) budget PolyTM.ratBle
  exact PolyTM.of_eq (fun d => by simp [guarded]) (PolyTM.ite c bitsTM
    (PolyTM.const _ id impossibleCBP.code))

theorem joined_to_intCBP : Reduces joinedProblem intCBP := by
  choose f hf using spec
  obtain ⟨m⟩ := guardedTM
  refine ⟨⟨f,fun x => (hf x).2,⟨m.toTM2ComputableAux,m.time,fun x => ?_⟩⟩⟩
  have h := m.outputsFun x
  simp only [id_eq,(hf x).1] at h
  exact h

end Hull.Difference.Joined
#print axioms Hull.Difference.Joined.joined_to_intCBP
