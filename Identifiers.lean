import Enumerate
noncomputable section
namespace Hull.Tensor.Local

variable {α : Type} {n a : ℕ}

def labels [Fintype α] {β : Type} (k : α → β) :=
  List.ofFn fun i => k ((Fintype.equivFin α).symm i)

def indexed (n : ℕ) (l : List α) := (List.range n).flatMap fun i => l.map (Prod.mk i)

lemma address (n : ℕ) : Lists (Fin.val (n:=n)) (List.range n) := by
  refine ⟨n,Equiv.refl _,?_⟩
  simp [List.ofFn_eq_map]

def groups (X : Kind → Type) (n : ℕ) :
    (Σ j : Fin (n*4), X (decode j).2) ≃ Fin n × (Σ k, X k) :=
  (Equiv.sigmaCongrLeft (β := fun p : Fin n × Kind => X p.2) decode).trans
    { toFun := fun ⟨⟨i,k⟩,t⟩ => (i,⟨k,t⟩)
      invFun := fun ⟨i,⟨k,t⟩⟩ => ⟨(i,k),t⟩
      left_inv := by rintro ⟨⟨i,k⟩,t⟩; rfl
      right_inv := by rintro ⟨i,⟨k,t⟩⟩; rfl }

def localIds (X : Kind → Type) [∀ i, Fintype (X i)] (n : ℕ) :=
  indexed n (labels (fun t : Sigma X => (Sum.inr t : Tag (Sigma X))))

def portIds (α : Type) (a : ℕ) :=
  indexed a (labels (fun b : Bool => (Sum.inl (some b) : Tag α)))

lemma locals (X : Kind → Type) [∀ i, Fintype (X i)] (n : ℕ) :
    Lists (fun p : Σ j : Fin (n*4), X (decode j).2 =>
      ((decode p.1).1.val,(Sum.inr ⟨(decode p.1).2,p.2⟩ : Tag (Sigma X)))) (localIds X n) := by
  apply ((address n).product (Lists.fixed (fun t : Sigma X =>
    (Sum.inr t : Tag (Sigma X))))).transport (groups X n).symm
  intro x
  exact congrArg (fun p : Fin n × Sigma X => (p.1.val,(Sum.inr p.2 : Tag (Sigma X))))
    ((groups X n).apply_symm_apply x)

lemma ports (α : Type) (a : ℕ) :
    Lists (fun p : Fin a × Bool => (p.1.val,(Sum.inl (some p.2) : Tag α))) (portIds α a) :=
  (address a).product (Lists.fixed (fun b : Bool => (Sum.inl (some b) : Tag α)))

def rowIds (n a : ℕ) : List RowId :=
  localIds Col n ++ portIds CTag a ++ [(0,.inl none)]

def varIds (n a : ℕ) : List (Key RTag) :=
  portIds RTag a ++ (localIds Row n ++ [(0,.inl none)])

def colIds (n a : ℕ) : List ColId :=
  (labels (id : Bool → Bool)).flatMap fun b => (varIds n a).map (Prod.mk b)

theorem rows_list (n a : ℕ) : Lists (rowKey (n:=n) (a:=a)) (rowIds n a) := by
  apply Lists.option
  apply ((locals Col n).sum (ports CTag a)).transport (Equiv.refl _)
  rintro (⟨j,t⟩|⟨i,b⟩) <;> rfl

theorem vars_list (n a : ℕ) : Lists (varKey (n:=n) (a:=a)) (varIds n a) := by
  have h : Lists (fun x => varKey (n:=n) (a:=a) (.inr x)) (localIds Row n ++ [(0,.inl none)]) :=
    Lists.option (locals Row n)
  apply ((ports RTag a).sum h).transport (Equiv.refl _)
  rintro (⟨i,b⟩|x) <;> rfl

theorem cols_list (n a : ℕ) :
    Lists (fun p : Bool × Var (Fin a) n => (p.1,varKey p.2)) (colIds n a) :=
  (Lists.fixed id).product (vars_list n a)

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.rows_list
#print axioms Hull.Tensor.Local.cols_list
