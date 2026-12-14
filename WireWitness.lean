import WireInput
open ConnLean
noncomputable section
namespace Hull.IntCBP
open Newton Wire

def totalSize (r c N b k q : ℕ) :=
  inputSize r c N b + (Available.startSize c q + c*2*(k*stepSize r c b k) +
    c*(12+10*b+k*11+10))

variable (p : IntCBP)
local notation "N" => p.code.length
local notation "D" => Fintype.card p.Axes

lemma lengths_cost {S : Set ℝ} (hd : smoothing N ∈ S) {y : p.Data} (hy : values y ⊆ S)
    {b n : ℕ} (hn : n ≤ 2^b) (k : ℕ) :
    Builds S (p.cols*(12+10*b+k*11+10)) (Set.range (p.candidate n k y)) := by
  conv => arg 2; lhs; rw [← Fintype.card_fin p.cols]
  apply Wire.Cost.family
  intro j
  have t := Wire.Cost.free hd
  have a := Wire.Cost.root ((PairCost.free hy j).norm_sq.add t.sq)
    (Wire.Cost.seed hn ‖lift (y j) (smoothing N)‖) k
  exact ((a.sub (t.div Wire.Cost.two)).add (Wire.Cost.two.mul t)).mono (by omega)

theorem generate_cost {b n k q : ℕ} (hp : precision N ≤ 2^b) (hn : n ≤ 2^b)
    {u : Fin p.cols → ℕ} (hu : ∀ j, u j ≤ 2*n)
    {a : p.Axes → ℕ} (ha : ∀ i, a i ≤ 4*2^q) {l : List (Finset p.Axes)} (hl : l.length = D) :
    let y := p.generate n k q u a l
    Builds ∅ (totalSize p.rows p.cols N b k q) (values y ∪ Set.range (p.candidate n k y)) := by
  obtain ⟨S,input,h⟩ := p.input_cost hp hn hu
  have r := h.run_cost (smoothing_pos N) hn k l (h.start_cost ha)
  have t := r.then_union (p.lengths_cost (Set.subset_union_left h.smooth)
    Set.subset_union_right hn k)
  have e : l.length = p.cols*2 := by simp [hl,Axes]
  rw [e] at t
  exact input.chain t

def budget :=
  totalSize p.rows p.cols N (encNat (seedBits N)).length (rounds N) (gridSize D)

theorem circuit_iff : p.yes ↔ ∃ (y : p.Data) (l : Fin p.cols → ℝ),
    Builds ∅ p.budget (values y ∪ Set.range l) ∧ p.accept y l := by
  refine ⟨fun yes => ?_,fun ⟨_,_,_,ok⟩ => p.accept_sound ok⟩
  obtain ⟨u,a,l,hu,ha,hl,ok⟩ := p.witness_iff.mp yes
  have hn := nat_size (seedBits N)
  have hp := (Nat.le_add_right (precision N) (N+6)).trans hn
  exact ⟨_,_,p.generate_cost (k:=rounds N) hp hn hu ha hl,ok⟩

end Hull.IntCBP
#print axioms Hull.IntCBP.circuit_iff
