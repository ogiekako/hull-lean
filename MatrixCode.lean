import ProgramTM
open ConnLean
noncomputable section
namespace Hull.Tensor.Local

variable {n a r s : ℕ} (f : Fin r ≃ Eqn (Fin a) n) (g : Fin s ≃ Bool × Var (Fin a) n)
  (c : Fin n → Cmd) (out : Fin a → Source)

def program : Program := (List.ofFn c,List.ofFn out)
def rowList := List.ofFn (fun i => rowKey (f i))
def colList := List.ofFn (fun i => ((g i).1,varKey (g i).2))

lemma get_at {α : Type} (v : Fin n → α) (z : α) (i : Fin n) :
    (List.ofFn v).getD i.val z = v i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

lemma cell_eq (i : Fin r) (j : Fin s) :
    cell (program c out) (rowKey (f i)) ((g j).1,varKey (g j).2) =
      (emit f g c out).mat i j := by
  have h := scalar_eq c out (cmdAt (program c out)) (outAt (program c out))
    (get_at c _) (get_at out _) (f i) (g j).2
  unfold cell
  dsimp only
  rw [h]
  rfl

lemma matrix_eq :
    matrixData (program c out) (rowList f) (colList g) =
      List.ofFn (fun i => List.ofFn ((emit f g c out).mat i)) := by
  unfold matrixData rowList colList
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  exact congrArg List.ofFn (funext (cell_eq f g c out i))

lemma encode_rows {α : Type} (e : α → List Bool) (v : Fin r → Fin s → α) :
    encList (encList e) (List.ofFn fun i => List.ofFn (v i)) =
      encFinFun (encFinFun e) v := by
  unfold encFinFun
  rw [← Function.comp_def (List.ofFn (n:=s)) v,← List.map_ofFn]
  symm
  apply encList_map_eq
  intro i; rfl

theorem matrix_code :
    encList (encList encGaussianInt) (matrixData (program c out) (rowList f) (colList g)) =
      encFinFun (encFinFun encGaussianInt) (emit f g c out).mat := by
  rw [matrix_eq,encode_rows]

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.matrix_code
