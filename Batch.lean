import Readout
open ConnLean Set
noncomputable section
namespace Hull.Calibration

variable {J K : Type} [Fintype J] [Fintype K] {n : ℕ} {E : Fin n → Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]

abbrev Ports (J K : Type) := (J × Bool) ⊕ K

def query (q : J → SLP × Bool) (j : J) := Tensor.phase (q j).1 (q j).2

def checks (w : Ports J K → ℂ) := ∀ j,
  (w (.inl (j,true))).re = 1 ∧ (w (.inl (j,true))).im = (w (.inl (j,false))).re

theorem batch (q : J → SLP × Bool)
    (F : Forms (Ports J K) E) {u : Ports J K → ℂ} (hu : F.Intended u)
    (out : ∀ j, u (.inl (j,true)) = Tensor.z (query q j))
    (ref : ∀ j, u (.inl (j,false)) = 1)
    {groups : Fin n → Set (Ports J K)} {M η C : ℝ}
    (ctrl : Control (fun j i => F.B j i (u i)) groups (range Sum.inl) M η)
    (hm : 0 ≤ M) (spare : K) (hs : ∀ j, F.B j (.inr spare) = 0)
    (cap : 3*Fintype.card J*(1+M/η)^n ≤ C) :
    (∃ w, F.Accepts C w ∧ checks w) ↔
      ∀ j, (PosSLP.Accepted (q j).1 ↔ (q j).2 = true) := by
  constructor
  · rintro ⟨w,hw,hc⟩ j
    apply (Tensor.phase_sign _ _).mp
    have s := (F.sound hu hw).2
    have t := hc j
    rw [s (.inl (j,true)),s (.inl (j,false)),out,ref] at t
    exact Tensor.Read.nonneg (a := query q j) (l := ‖w (.inl (j,true))‖)
      (k := ‖w (.inl (j,false))‖) ⟨norm_nonneg _,norm_nonneg _,by simpa using t⟩
  · intro correct
    choose l k hk using fun j => (Tensor.circuit_read _ _).mpr (correct j)
    let a : Ports J K → ℝ := Sum.elim (fun p => if p.2 then l p.1 else k p.1) (fun _ => 0)
    have ha : ∀ i, 0 ≤ a i := by
      rintro (⟨j,b⟩|i)
      · cases b
        · exact (hk j).1.2.1
        · exact (hk j).1.1
      exact le_rfl
    have cost : ∑ i, a i ≤ 3*Fintype.card J := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      have t := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hk j).2
      simpa [a,Fintype.sum_bool,mul_comm,add_comm] using t
    have fac : 0 ≤ (1+M/η)^n := by have := ctrl.pos; positivity
    obtain ⟨w,hw,fix⟩ := F.extend hu ctrl hm (.inr spare) (by simp) hs a ha
      ((mul_le_mul_of_nonneg_right cost fac).trans cap)
    refine ⟨w,hw,fun j => ?_⟩
    rw [fix _ (mem_range_self (j,true)),fix _ (mem_range_self (j,false)),out,ref]
    simpa [a,query] using (hk j).1.2.2

end Hull.Calibration
#print axioms Hull.Calibration.batch
