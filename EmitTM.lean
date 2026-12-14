import RightTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local

def amount (p : Program) := allowance p.2.length (p.1.length*4) 9

private lemma power (b : ℕ) :
    PolyTM (encList encCmd) encNat (fun l => b^(l.length*4)) := by
  have m := (PolyTM.listLen splitCmd).comp (PolyTM.natMulConst 4)
  have t : PolyTM (encList encCmd) encNat (fun l => l.length*4) :=
    PolyTM.of_eq (fun l => Nat.mul_comm 4 l.length) m
  refine PolyTM.natPow_on (PolyTM.const _ _ b) t (Polynomial.X*Polynomial.C 4) ?_
  intro l
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  exact Nat.mul_le_mul_right 4 (Nat.le_of_succ_le (encList_length_ge _ _))

lemma amountTM : PolyTM encProgram encNat amount := by
  have a := (PolyTM.listLen splitSource).comp (PolyTM.natMulConst 3)
  have t : PolyTM encProgram encNat (fun p => 3*p.2.length) := PolyTM.snd.comp a
  have u : PolyTM encProgram encNat (fun p => (1+2^23*limit 9)^(p.1.length*4)) :=
    PolyTM.fst.comp (power _)
  have v := PolyTM.comp₂ t u PolyTM.natMul
  exact v

def outputBits (p : Program) (rows : List RowId) (cols : List ColId) :=
  encUnary cols.length ++ encList (encList encGaussianInt) (matrixData p rows cols) ++
    encList encGaussianInt (rows.map (rightEntry (amount p))) ++ encNat (2*amount p)

lemma encoded {D α : Type} {e : D → List Bool} {b : α → List Bool} {f : D → α}
    (h : PolyTM e b f) : PolyTM e id (fun d => b (f d)) := h.comp (PolyTM.reindex fun _ => rfl)

lemma countCols : PolyTM (encList encCol) encUnary List.length := by
  apply PolyTM.natToUnary (PolyTM.listLen splitCol) Polynomial.X
  intro l
  rw [Polynomial.eval_X]
  exact Nat.le_of_succ_le (encList_length_ge _ _)

theorem outputTM {D : Type} {e : D → List Bool} {p : D → Program}
    {r : D → List RowId} {s : D → List ColId}
    (hp : PolyTM e encProgram p) (hr : PolyTM e (encList encRow) r)
    (hs : PolyTM e (encList encCol) s) :
    PolyTM e id (fun d => outputBits (p d) (r d) (s d)) := by
  have b := hp.comp amountTM
  have m := PolyTM.comp₂ (hp.pair hs) hr matrixPoly
  have v := PolyTM.comp₂ b hr rightPoly
  exact (((encoded (hs.comp countCols)).append_bits (encoded m)).append_bits (encoded v)).append_bits
    (encoded (b.comp (PolyTM.natMulConst 2)))

variable {n a r s : ℕ} (f : Fin r ≃ Eqn (Fin a) n) (g : Fin s ≃ Bool × Var (Fin a) n)
  (c : Fin n → Cmd) (out : Fin a → Source)

theorem output_code :
    outputBits (program c out) (rowList f) (colList g) = (emit f g c out).code := by
  have h : amount (program c out) = allowance (Fintype.card (Fin a)) (n*4) 9 := by
    simp only [amount,program,List.length_ofFn,Fintype.card_fin]
  have v : (rowList f).map (rightEntry (amount (program c out))) =
      List.ofFn (emit f g c out).rhs := by
    rw [h,rowList,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact right_eq (f i) _
  unfold outputBits
  rw [matrix_code,v,h,show (colList g).length = s by simp [colList]]
  rfl

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.outputTM
#print axioms Hull.Tensor.Local.output_code
