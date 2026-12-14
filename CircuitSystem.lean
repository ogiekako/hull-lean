import GaussianRows
open Set ConnLean
open scoped Classical
noncomputable section
namespace Hull.Tensor
open Calibration

variable {n L : ℕ} {p : Fin n → Block} {A : Type} [Fintype A]

lemma row_count (A : Type) [Fintype A] (p : Fin n → Block) :
    Fintype.card (Rows A p) ≤ 16*n+2*Fintype.card A+1 := by
  have d := Finset.sum_le_sum (s := Finset.univ) fun j => fun _ => (p j).dims.1
  simp only [Rows,EqIndex,Fintype.card_option,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at d ⊢
  omega

lemma col_count (A : Type) [Fintype A] (p : Fin n → Block) :
    Fintype.card (Bool × Slots A p) ≤ 64*n+4*Fintype.card A+2 := by
  have d := Finset.sum_le_sum (s := Finset.univ) fun j => fun _ => (p j).dims.2
  simp only [Slots,Ports,Extra,Fintype.card_option,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_bool,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at d ⊢
  omega

def feasible (e : Slots A p → Expansion p L) (C : ℕ) :=
  ∃ v : Bool × Slots A p → ℂ,
    (∀ r, ∑ k, doubled (system e r) k * v k = 2*(rhs C r:ℂ)) ∧
    (∑ k, ‖v k‖) ≤ 2*(C:ℝ)

def allowance (a n L : ℕ) := 3*a*(1+2^23*limit L)^n

def budget (q : A → SLP × Bool) := allowance (Fintype.card A) (sizeBound q) (precision q)

theorem calibrated_at {N : ℕ} {q : A → SLP × Bool} {e : Slots A p → Expansion p L}
    (h : Calibrated q p e) (hn : n ≤ N) :
    feasible e (allowance (Fintype.card A) N L) ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true) := by
  have cap : 3*(Fintype.card A:ℝ)*(1+8*(limit L:ℝ)/eta)^n ≤ (allowance (Fintype.card A) N L:ℝ) := by
    unfold allowance
    push_cast
    rw [show 8*(limit L:ℝ)/eta = 8388608*limit L by unfold eta; ring]
    have h1 : (1:ℝ) ≤ 1+8388608*limit L := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hn) (by positivity)
  have spare (j : Fin n) : (forms e).B j (.inr none) = 0 := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    intro t
    simp [forms,h.spare,constant,transpose,normal]
  exact batch_complex (forms e) (basis p) q (intended h.eval (target_unit q p))
    (fun _ => rfl) (fun _ => rfl) h.control (by positivity) none spare cap

theorem calibrated_iff {q : A → SLP × Bool} {e : Slots A p → Expansion p (precision q)}
    (h : Calibrated q p e) (hn : n ≤ sizeBound q) :
    feasible e (budget q) ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true) :=
  calibrated_at h hn

/-- One Gaussian-rational system of polynomial dimensions for simultaneous
    answer checking. Bit complexity of forming its entries is a separate claim. -/
theorem circuit_system (q : A → SLP × Bool) :
    ∃ n ≤ ∑ i, groupBound (q i).1.numGates,
    ∃ (p : Fin n → Block) (e : Slots A p → Expansion p (precision q)),
      Calibrated q p e ∧
      Fintype.card (Rows A p) ≤ 16*n+2*Fintype.card A+1 ∧
      Fintype.card (Bool × Slots A p) ≤ 64*n+4*Fintype.card A+2 ∧
      (∀ r k, Box (precision q+1) (doubled (system e r) k)) ∧
      (∀ r : Rows A p, Gaussian (2*(rhs (budget q) r:ℂ))) ∧
      (feasible e (budget q) ↔ ∀ i, (PosSLP.Accepted (q i).1 ↔ (q i).2 = true)) := by
  obtain ⟨m,hm,b,f,h⟩ := assemble q
  exact ⟨m,hm,b,f,h,row_count A b,col_count A b,doubled_grid f,rhs_q _,calibrated_iff h hm⟩

end Hull.Tensor
#print axioms Hull.Tensor.circuit_system
