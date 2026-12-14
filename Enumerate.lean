import EmitTM
noncomputable section
namespace Hull.Tensor.Local

variable {α β γ δ : Type}

/-- Enumeration with a prescribed list of machine-readable labels. -/
def Lists (k : α → β) (l : List β) :=
  ∃ n, ∃ f : Fin n ≃ α, List.ofFn (fun i => k (f i)) = l

namespace Lists

lemma fixed [Fintype α] (k : α → β) :
    Lists k (List.ofFn (fun i => k ((Fintype.equivFin α).symm i))) :=
  ⟨_,_,rfl⟩

lemma transport {k : α → β} {l : List β} (h : Lists k l)
    (e : α ≃ γ) (g : γ → β) (eq : ∀ x, g (e x) = k x) : Lists g l := by
  obtain ⟨n,f,rfl⟩ := h
  exact ⟨n,f.trans e,congrArg List.ofFn (funext fun i => eq (f i))⟩

lemma sum {k : α → β} {l : List β} {g : γ → β} {m : List β}
    (h : Lists k l) (u : Lists g m) : Lists (Sum.elim k g) (l ++ m) := by
  obtain ⟨n,f,rfl⟩ := h
  obtain ⟨p,t,rfl⟩ := u
  refine ⟨n+p,finSumFinEquiv.symm.trans (Equiv.sumCongr f t),?_⟩
  rw [List.ofFn_add]
  have left (i : Fin n) : finSumFinEquiv.symm (Fin.castLE (Nat.le_add_right n p) i) =
      Sum.inl i := finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm
  have right (i : Fin p) : finSumFinEquiv.symm (Fin.natAdd n i) =
      Sum.inr i := finSumFinEquiv.symm_apply_eq.mpr (finSumFinEquiv_apply_right i).symm
  simp only [Equiv.trans_apply,left,right,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr]

lemma option {k : Option α → β} {l : List β} (h : Lists (fun x => k (some x)) l) :
    Lists k (l ++ [k none]) := by
  have u : Lists (fun _ : Unit => k none) [k none] := by
    refine ⟨1,finOneEquiv,?_⟩
    simp
  apply (h.sum u).transport (Equiv.optionEquivSumPUnit α).symm
  rintro (x|x) <;> rfl

lemma product {k : α → β} {l : List β} {g : γ → δ} {m : List δ}
    (h : Lists k l) (u : Lists g m) :
    Lists (fun x : α × γ => (k x.1,g x.2)) (l.flatMap fun i => m.map (Prod.mk i)) := by
  obtain ⟨n,f,rfl⟩ := h
  obtain ⟨p,t,rfl⟩ := u
  refine ⟨n*p,finProdFinEquiv.symm.trans (Equiv.prodCongr f t),?_⟩
  rw [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have e : finProdFinEquiv.symm (finProdFinEquiv (i,j)) = (i,j) :=
    finProdFinEquiv.symm_apply_apply _
  rw [show finProdFinEquiv (i,j) = ⟨i.val*p+j.val,by
       have := Nat.mul_le_mul_right p i.isLt
       rw [Nat.succ_mul] at this
       omega⟩ by ext; rw [finProdFinEquiv_apply_val]; simp [Nat.add_comm,Nat.mul_comm]] at e
  simp only [Equiv.trans_apply,e]
  rfl

end Lists
end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Lists.product
