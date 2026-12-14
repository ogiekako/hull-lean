import SystemLength
open ConnLean
open scoped Classical
noncomputable section
namespace Hull.Tensor
open Calibration

variable {n : ℕ} {A : Type} [Fintype A] (q : A → SLP × Bool) {p : Fin n → Block}

def integerSystem (e : Slots A p → Expansion p (precision q)) : IntCBP :=
  pack (fun r => doubled (system e r)) (fun r => 2*(rhs (budget q) r:ℂ)) (2*budget q) (precision q+1)

def outputLength (s : ℕ) :=
  let N := groupsMax s
  systemLength (16*N+2*s+1) (64*N+4*s+2) (entryBits s N (depth N+3))

theorem integer_at {N L r s : ℕ} (f : Fin r ≃ Rows A p) (g : Fin s ≃ Bool × Slots A p)
    {e : Slots A p → Expansion p L}
    (h : Calibrated q p e) (hn : n ≤ N) :
    (packWith f g (fun r => doubled (system e r))
      (fun r => 2*(rhs (allowance (Fintype.card A) N L) r:ℂ)) (2*allowance (Fintype.card A) N L) (L+1)).short (entryBits (Fintype.card A) N L) ∧
    ((packWith f g (fun r => doubled (system e r))
      (fun r => 2*(rhs (allowance (Fintype.card A) N L) r:ℂ)) (2*allowance (Fintype.card A) N L) (L+1)).yes ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  have b : 2*allowance (Fintype.card A) N L ≤ 2^entryBits (Fintype.card A) N L := by
    exact (allowance_bound _ _ _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right (budgetBits _ _ _) _))
  have hb (r : Rows A p) :
      ∃ g : GaussianInt, g.toComplex = 2*(rhs (allowance (Fintype.card A) N L) r:ℂ) * factor (L+1) ∧
        Short (entryBits (Fintype.card A) N L) g := by
    exact clear_rhs r _ _ _
  have t := packWith_spec f g (fun r => doubled (system e r)) (fun r => 2*(rhs (allowance (Fintype.card A) N L) r:ℂ))
    (2*allowance (Fintype.card A) N L) (L+1) _ (doubled_grid e) hb b (Nat.le_add_left _ _)
  refine ⟨t.1,t.2.trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact calibrated_at h hn

theorem integer_spec {e : Slots A p → Expansion p (precision q)}
    (h : Calibrated q p e) (hn : n ≤ sizeBound q) :
    (integerSystem q e).short (entryBits (Fintype.card A) (sizeBound q) (precision q)) ∧
    ((integerSystem q e).yes ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  exact integer_at q (Fintype.equivFin _).symm (Fintype.equivFin _).symm h hn

variable {a : ℕ} (q : Fin a → SLP × Bool)

theorem integer_length {e : Slots (Fin a) p → Expansion p (precision q)}
    (h : Calibrated q p e) (hn : n ≤ sizeBound q) :
    (integerSystem q e).code.length ≤ outputLength (answers q).length := by
  apply (IntCBP.length (integer_spec q h hn).1).trans
  rw [Fintype.card_fin]
  let s := (answers q).length
  have ha : a ≤ s := (Nat.le_add_right _ _).trans (answer_bound q)
  have hm : sizeBound q ≤ groupsMax s := size_bound q
  have hn' := hn.trans hm
  have r : (integerSystem q e).rows ≤ 16*groupsMax s+2*s+1 := by
    apply (row_count (Fin a) p).trans
    rw [Fintype.card_fin]; omega
  have c : (integerSystem q e).cols ≤ 64*groupsMax s+4*s+2 := by
    apply (col_count (Fin a) p).trans
    rw [Fintype.card_fin]; omega
  have bits : entryBits a (sizeBound q) (precision q) ≤ entryBits s (groupsMax s) (depth (groupsMax s)+3) := by
    unfold entryBits budgetBits precision depth
    gcongr
  change _ ≤ systemLength (16*groupsMax s+2*s+1) (64*groupsMax s+4*s+2)
    (entryBits s (groupsMax s) (depth (groupsMax s)+3))
  unfold systemLength
  gcongr

theorem answer_system :
    ∃ n ≤ sizeBound q, ∃ (p : Fin n → Block) (e : Slots (Fin a) p → Expansion p (precision q)),
      Calibrated q p e ∧ (integerSystem q e).code.length ≤ outputLength (answers q).length ∧
      ((integerSystem q e).yes ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  obtain ⟨m,hm,b,f,h⟩ := assemble q
  exact ⟨m,hm,b,f,h,integer_length q h hm,(integer_spec q h hm).2⟩

end Hull.Tensor
#print axioms Hull.Tensor.answer_system
