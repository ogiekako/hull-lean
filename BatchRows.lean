import ComplexRows
open ConnLean Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.Calibration

variable {J K : Type} [Fintype J] [Fintype K] {n : ℕ} {E : Fin n → Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    {D : Fin n → Type}

abbrev EqIndex (J : Type) (D : Fin n → Type) := Option ((Σ j, D j) ⊕ (J × Bool))

variable (F : Forms (Ports J K) E) (basis : ∀ j, Basis (D j) ℝ (E j))

def equations : EqIndex J D → Row (Ports J K)
  | none =>
    { toFun := fun w => ∑ i, ⟪F.a i,w i⟫
      map_add' := by intros; simp [inner_add_right,Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,real_inner_smul_right,Finset.mul_sum] }
  | some (.inl ⟨j,t⟩) =>
    { toFun := fun w => (basis j).repr (∑ i, F.B j i (w i)) t
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply,RingHom.id_apply,map_smul,Finsupp.smul_apply,← Finset.smul_sum] }
  | some (.inr (j,true)) =>
    { toFun := fun w => (w (.inl (j,true))).re
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  | some (.inr (j,false)) =>
    { toFun := fun w => (w (.inl (j,true))).im - (w (.inl (j,false))).re
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [mul_sub] }

def rhs (C : ℝ) : EqIndex J D → ℝ
  | none => C
  | some (.inl _) => 0
  | some (.inr (_,b)) => if b then 1 else 0

lemma equations_iff (C : ℝ) (w : Ports J K → ℂ) :
    (∀ r, equations F basis r w = rhs C r) ↔
      F.Balanced w ∧ ∑ i, ⟪F.a i,w i⟫ = C ∧ checks w := by
  constructor
  · intro h
    refine ⟨fun j => ?_,h none,fun j => ⟨h (some (.inr (j,true))),?_⟩⟩
    · apply (basis j).repr.injective
      rw [map_zero]
      ext t
      exact h (some (.inl ⟨j,t⟩))
    · exact sub_eq_zero.mp (h (some (.inr (j,false))))
  · rintro ⟨bal,tot,h⟩ (_| (⟨j,t⟩ | ⟨j,b⟩))
    · exact tot
    · change (basis j).repr (∑ i, F.B j i (w i)) t = 0
      rw [bal j,map_zero]; rfl
    · cases b
      · exact sub_eq_zero.mpr (h j).2
      · exact (h j).1

variable [DecidableEq J] [DecidableEq K]

theorem batch_complex (q : J → SLP × Bool) {u : Ports J K → ℂ} (hu : F.Intended u)
    (out : ∀ j, u (.inl (j,true)) = Tensor.z (query q j))
    (ref : ∀ j, u (.inl (j,false)) = 1)
    {groups : Fin n → Set (Ports J K)} {M η C : ℝ}
    (ctrl : Control (fun j i => F.B j i (u i)) groups (range Sum.inl) M η)
    (hm : 0 ≤ M) (spare : K) (hs : ∀ j, F.B j (.inr spare) = 0)
    (cap : 3*Fintype.card J*(1+M/η)^n ≤ C) :
    (∃ v : Bool × Ports J K → ℂ,
      (∀ r, ∑ k, doubled (equations F basis r) k * v k = 2*(rhs C r:ℂ)) ∧
      (∑ k, ‖v k‖) ≤ 2*C) ↔
      ∀ j, (PosSLP.Accepted (q j).1 ↔ (q j).2 = true) := by
  rw [← complex_rows,← batch q F hu out ref ctrl hm spare hs cap]
  apply exists_congr
  intro w
  rw [equations_iff]
  unfold Forms.Accepts charge
  tauto

end Hull.Calibration
#print axioms Hull.Calibration.batch_complex
