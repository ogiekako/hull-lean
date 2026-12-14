import LinearPrice
open Matrix
open scoped Classical
noncomputable section
namespace Hull.Hoffman

variable {α ι κ : Type} [Fintype α] [Fintype ι] [Fintype κ]
  (A : Matrix ι (Option κ) ℤ) (B : α → κ → ℂ) (K U P : ℝ)

abbrev Slot (α ι κ : Type) := α ⊕ (Bool × κ) ⊕ (Bool × ι)

def graph : Graph (Slot α ι κ) κ where
  coeff
    | .inl i => B i
    | .inr (.inl (s,k)) => fun j => if j = k then (if s then 1 else -1) else 0
    | .inr (.inr (_,i)) => fun j => (P:ℂ) * ↑(real A i (some j))
  bias
    | .inl _ => 0
    | .inr (.inl _) => K
    | .inr (.inr (s,i)) => (P:ℂ) * ((if s then (U:ℂ) else 0) + ↑(real A i none))
  plus j := .inr (.inl (true,j))
  minus j := .inr (.inl (false,j))

omit [Fintype α] [Fintype ι] in
lemma coord_eval (x : κ → ℝ) (s : Bool) (j : κ) :
    (graph A B K U P).eval x (.inr (.inl (s,j))) =
      ((if s then K + x j else K - x j) : ℝ) := by
  cases s <;> simp [graph,Graph.eval,sub_eq_add_neg]

omit [Fintype α] [Fintype ι] in
lemma slack_eval (x : κ → ℝ) (s : Bool) (i : ι) :
    (graph A B K U P).eval x (.inr (.inr (s,i))) =
      (P * ((if s then U else 0) + affine A x i) : ℝ) := by
  cases s <;> simp [graph,Graph.eval,affine_expand,Finset.mul_sum,mul_add,mul_assoc,add_assoc]

omit [Fintype α] [Fintype ι] in
lemma anchored : (graph A B K U P).Anchored := by
  intro x j
  change (graph A B K U P).eval x (.inr (.inl (true,j))) -
    (graph A B K U P).eval x (.inr (.inl (false,j))) = _
  rw [coord_eval,coord_eval]
  simp; ring

lemma graph_price (hp : 0 ≤ P) (x : κ → ℝ) :
    (∑ i, ‖(graph A B K U P).eval x i‖) = paired A (price B) K U P x := by
  have e (i : α) : (graph A B K U P).eval x (.inl i) = image B x i := by
    simp [graph,Graph.eval,image]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,e,coord_eval,
    slack_eval,ite_true,Bool.false_eq_true,ite_false,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg hp,zero_add,paired,price,chargePairs,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have a (j) : |K - x j| = |x j - K| := abs_sub_comm _ _
  have b (j) : 2*K + (x j - K) = K + x j := by ring
  simp_rw [a,b]
  ring

variable {A B K U} {S : ℕ} {T L : ℝ}

theorem linear_to_complex (b : Bounds A S) (c : Cost (price B) L) (ht : 0 ≤ T)
    (box : ∀ x, (∀ i, affine A x i ≤ 0) →
      (∀ j, |x j| ≤ K) ∧ (∀ i, -U ≤ affine A x i)) :
    (∃ x, (∀ i, affine A x i ≤ 0) ∧ price B x ≤ T) ↔
    let m := Fintype.card ι
    let n := Fintype.card κ
    let p := weight m n S L T
    let g := graph A B K U p
    ∃ v : Bool × Slot α ι κ → ℂ, (∀ r, ∑ i, g.matrix r i * v i = g.rhs r) ∧
      (∑ i, ‖v i‖) ≤ 2 * limit m n T K U p := by
  have hp : 0 ≤ weight (Fintype.card ι) (Fintype.card κ) S L T := by
    have := c.pos
    unfold weight
    positivity
  dsimp only
  rw [pairs_iff b c ht box,← Graph.iff_budget _ (anchored A B K U _)]
  exact exists_congr fun x => by rw [graph_price _ _ _ _ _ hp]

end Hull.Hoffman
#print axioms Hull.Hoffman.linear_to_complex
