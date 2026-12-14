import LinearGroup
open Set ConnLean
noncomputable section
namespace Hull.Tensor
open Calibration

variable {n L : ℕ} {p : Fin n → Block} {A : Type} [Fintype A]

abbrev Extra (p : Fin n → Block) := Option (Σ j, (p j).R)
abbrev Slots (A : Type) (p : Fin n → Block) := Ports A (Extra p)

def slot (A : Type) (p : Fin n → Block) (j : Fin n) (i : (p j).R) : Slots A p :=
  .inr (some ⟨j,i⟩)

def blocks (A : Type) (p : Fin n → Block) (j : Fin n) := range (slot A p j)

def targetDir (q : A → SLP × Bool) (p : Fin n → Block) : Slots A p → ℂ
  | .inl (i,true) => z (query q i)
  | .inl (_,false) => 1
  | .inr none => 1
  | .inr (some ⟨j,i⟩) => (p j).u i

omit [Fintype A] in
lemma target_unit (q : A → SLP × Bool) (p : Fin n → Block) :
    ∀ i, ‖targetDir q p i‖ = 1 := by
  rintro (⟨i,b⟩|(_|⟨j,i⟩))
  · cases b <;> simp [targetDir,z_unit]
  · simp [targetDir]
  exact (p j).unit i

def constant (p : Fin n → Block) (L : ℕ) : Expansion p L where
  a := 1
  c := fun _ _ => 0
  qa := ⟨Grid.one _,Grid.zero _⟩
  qc := fun _ _ => ⟨Grid.zero _,Grid.zero _⟩

structure Calibrated (q : A → SLP × Bool) (p : Fin n → Block) (e : Slots A p → Expansion p L) : Prop where
  eval : ∀ i, (e i).eval = targetDir q p i
  diagonal : ∀ j i, (e (slot A p j i)).c j = (p j).c i
  triangular : ∀ j i, (e (slot A p j i)).stops (j.val+1)
  spare : e (.inr none) = constant p L

def precision (q : A → SLP × Bool) := depth (sizeBound q)+3

theorem assemble (q : A → SLP × Bool) :
    ∃ n ≤ ∑ i, groupBound (q i).1.numGates,
      ∃ (p : Fin n → Block) (e : Slots A p → Expansion p (precision q)), Calibrated q p e := by
  obtain ⟨W,h,u⟩ := chain_batch q
  obtain ⟨m,hm,p,hp,le⟩ := h.flatten
  have leq : depth (sizeBound q) ≤ precision q := by unfold precision; omega
  have hpo : Ordered p (precision q) := fun j i => (hp j i).pad leq
  choose out ho _ using fun i => expand_complex (((u i).mono le).pad leq)
  choose row hr hd ht using fun j i => expand_row hpo (by unfold precision; omega) j i
  let e : Slots A p → Expansion p (precision q)
    | .inl (i,true) => out i
    | .inl (_,false) => constant p (precision q)
    | .inr none => constant p (precision q)
    | .inr (some ⟨j,i⟩) => row j i
  refine ⟨m,hm,p,e,?_,hd,ht,rfl⟩
  rintro (⟨i,b⟩|(_|⟨j,i⟩))
  · cases b
    · simp [e,targetDir,constant,Expansion.eval]
    exact ho i
  · simp [e,targetDir,constant,Expansion.eval]
  exact hr j i

variable {q : A → SLP × Bool} {e : Slots A p → Expansion p L}

lemma Box.norm_le {x : ℂ} (h : Box L x) : ‖x‖ ≤ 2*(limit L:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  have r := pow_le_pow_left₀ (abs_nonneg _) h.1.2 2
  have i := pow_le_pow_left₀ (abs_nonneg _) h.2.2 2
  rw [sq_abs] at r i
  nlinarith

omit [Fintype A] in
lemma column_bound (e : Slots A p → Expansion p L) (j : Fin n) (i : Slots A p) (x : ℂ)
    (hx : ‖x‖ = 1) : ‖(forms e).B j i x‖ ≤ 8*(limit L:ℝ) := by
  have h (a : (p j).D) : ‖((forms e).B j i x) a‖ ≤ 2*(limit L:ℝ) := by
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm (star x * (e i).c j a)).trans
    rw [norm_mul,norm_star,hx,one_mul]
    exact ((e i).qc j a).norm_le
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,le_trans (b := ∑ _ : (p j).D, (2*(limit L:ℝ))^2) ?_ ?_⟩
  · exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have d : (Fintype.card (p j).D:ℝ) ≤ 16 := by exact_mod_cast (p j).dims.1
  exact (mul_le_mul_of_nonneg_right d (sq_nonneg _)).trans_eq (by ring)

omit [Fintype A] in
lemma Calibrated.control (h : Calibrated q p e) :
    Control (fun j i => (forms e).B j i (targetDir q p i))
      (blocks A p) (range Sum.inl) (8*(limit L:ℝ)) eta := by
  refine ⟨by unfold eta; positivity,fun j i => column_bound e j i _ (target_unit q p i),?_,?_,?_⟩
  · intro j
    apply (p j).ball.trans
    apply convexHull_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨slot A p j i,mem_range_self i,?_⟩
    simp only [forms,h.diagonal]; rfl
  · intro j k lt i hi
    obtain ⟨a,rfl⟩ := hi
    apply PiLp.ext
    intro t
    simp [forms,transpose,normal,h.triangular j a k lt]
  · intro j
    rw [disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨a,ha⟩
    cases ha

end Hull.Tensor
#print axioms Hull.Tensor.assemble
#print axioms Hull.Tensor.Calibrated.control
