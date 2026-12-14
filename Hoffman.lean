import GramBound
open Matrix
open scoped Classical
noncomputable section
namespace Hull.Hoffman

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : ℕ} {A : Matrix ι κ ℤ}

structure Bounds (A : Matrix ι κ ℤ) (S : ℕ) : Prop where
  one : 1 ≤ S
  rows : Fintype.card ι ≤ S
  cols : Fintype.card κ ≤ S
  entry : ∀ i j, |real A i j| ≤ S

lemma direction (b : Bounds A S) (s : Finset ι)
    (hs : LinearIndepOn ℝ (real A).row ↑s) (i : ι) :
    ∃ z : κ → ℝ, (∀ k ∈ s, real A k ⬝ᵥ z = if k = i then 1 else 0) ∧
      ∀ j, |z j| ≤ (stepBound (Fintype.card ι) S : ℝ) := by
  let B : Matrix (↥s) κ ℤ := Matrix.of fun k j => A k.val j
  have m : Fintype.card ↥s ≤ Fintype.card ι :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨z,hz,hb⟩ := correction B hs b.one (m.trans b.rows) b.cols
    (fun k => b.entry k.val) (fun k => if k.val = i then 1 else 0)
    (fun k => by split <;> simp)
  refine ⟨z,fun k hk => congrFun hz ⟨k,hk⟩,fun j => (hb j).trans ?_⟩
  exact_mod_cast pow_le_pow_right₀ b.one (show 4*Fintype.card ↥s+2 ≤ 4*Fintype.card ι+2 by omega)

omit [Fintype ι] in
lemma new_row (x : κ → ℝ) (s : Finset ι) (hs : LinearIndepOn ℝ (real A).row ↑s)
    (hx : ∀ j ∈ s, real A j ⬝ᵥ x = 0) (i : ι) (hi : 0 < real A i ⬝ᵥ x) :
    LinearIndepOn ℝ (real A).row ↑(insert i s : Finset ι) := by
  rw [Finset.coe_insert]
  apply hs.insert
  intro h
  apply hi.ne'
  change (real A).row i ⬝ᵥ x = 0
  generalize (real A).row i = w at h ⊢
  induction h using Submodule.span_induction with
  | mem w hw => obtain ⟨j,hj,rfl⟩ := hw; exact hx j hj
  | zero => exact zero_dotProduct _
  | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
  | smul c a _ ha => rw [smul_dotProduct,ha,smul_zero]

def growth (m n S : ℕ) := stepBound m S + (1 + n*S*stepBound m S)

theorem repair (b : Bounds A S) (k : ℕ) (s : Finset ι)
    (hc : Fintype.card ι ≤ s.card + k) (hs : LinearIndepOn ℝ (real A).row ↑s)
    (x : κ → ℝ) (hx : ∀ j ∈ s, real A j ⬝ᵥ x = 0)
    (ε : ℝ) (he : 0 ≤ ε) (err : ∀ j, real A j ⬝ᵥ x ≤ ε) :
    ∃ y : κ → ℝ, (∀ j, real A j ⬝ᵥ y ≤ 0) ∧
      ∀ j, |x j - y j| ≤ (growth (Fintype.card ι) (Fintype.card κ) S : ℝ)^k * ε := by
  induction k using Nat.strong_induction_on generalizing s x ε with
  | h k ih =>
    by_cases ok : ∀ i, real A i ⬝ᵥ x ≤ 0
    · exact ⟨x,ok,fun j => by rw [sub_self,abs_zero]; positivity⟩
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    have ni : i ∉ s := fun h => hi.ne' (hx i h)
    have ct := Finset.card_insert_of_notMem ni
    have cu := (insert i s).card_le_univ
    cases k with
    | zero => omega
    | succ k =>
      have ht := new_row x s hs hx i hi
      obtain ⟨z,hz,hb⟩ := direction b _ ht i
      let u := x - (real A i ⬝ᵥ x) • z
      have pin (j) (hj : j ∈ insert i s) : real A j ⬝ᵥ u = 0 := by
        dsimp only [u]
        rw [dotProduct_sub,dotProduct_smul,hz j hj,smul_eq_mul]
        split
        · subst j; ring
        next h => rw [hx j ((Finset.mem_insert.mp hj).resolve_left h)]; ring
      let C : ℝ := stepBound (Fintype.card ι) S
      let D : ℝ := 1 + Fintype.card κ * S * C
      have d : 0 ≤ D := by unfold D C; positivity
      have eu (j) : real A j ⬝ᵥ u ≤ D*ε := by
        dsimp only [u]
        rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
        have l := (abs_le.mp (dot_bound (x:=real A j) (b.entry j) hb)).1
        have a := mul_le_mul_of_nonneg_left l hi.le
        have w := mul_le_mul_of_nonneg_right (err i)
          (show (0:ℝ) ≤ Fintype.card κ * (S*C) by unfold C; positivity)
        unfold D C at w ⊢
        linarith only [err j,a,w]
      obtain ⟨y,hy,move⟩ := ih k (by omega) (insert i s) (by omega) ht u pin _ (mul_nonneg d he) eu
      refine ⟨y,hy,fun j => (abs_sub_le _ (u j) _).trans ?_⟩
      have small : |x j - u j| ≤ C*ε := by
        simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_sub_cancel,abs_mul,abs_of_pos hi]
        rw [mul_comm C]
        exact mul_le_mul (err i) (hb j) (abs_nonneg _) he
      have g : (growth (Fintype.card ι) (Fintype.card κ) S : ℝ) = C+D := by
        simp [growth,C,D]
      apply (add_le_add small (move j)).trans
      rw [g,pow_succ]
      have one : 1 ≤ C+D := by
        have c : 0 ≤ C := by unfold C; positivity
        unfold D
        linarith [show (0:ℝ) ≤ Fintype.card κ * S * C by positivity]
      have t := le_mul_of_one_le_left (show 0 ≤ C*ε by unfold C; positivity)
        (one_le_pow₀ (n:=k) one)
      linarith only [t]

def factor (m n S : ℕ) := growth m n S ^ m

theorem homogeneous (b : Bounds A S) (x : κ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
    (err : ∀ j, real A j ⬝ᵥ x ≤ ε) :
    ∃ y : κ → ℝ, (∀ j, real A j ⬝ᵥ y ≤ 0) ∧
      ∀ j, |x j - y j| ≤ (factor (Fintype.card ι) (Fintype.card κ) S : ℝ) * ε := by
  rw [factor,Nat.cast_pow]
  exact repair b _ ∅ (by simp) (by rw [Finset.coe_empty]; exact linearIndepOn_empty _ _)
    x (by simp) ε he err

end Hull.Hoffman
#print axioms Hull.Hoffman.homogeneous
