import Groups
open Set ConnLean
noncomputable section
namespace Hull.Tensor

inductive Chain (cap : ℕ) (V : Span) : ℕ → Span → Prop where
  | start : Chain cap V 0 V
  | push {n W} (b : Block) : Chain cap V n W → b.ready W cap → Chain cap V (n+1) (grow W b)
  | pad {n k W} : Chain cap V n W → n ≤ k → Chain cap V k W

variable {V W U : Span} {n k d cap : ℕ} {S T : Set ℂ} {x : ℂ}

lemma Chain.le (h : Chain cap V n W) : V ≤ W := by
  induction h with
  | start => exact le_rfl
  | push b _ _ ih => exact ih.trans (old _ b)
  | pad _ _ ih => exact ih

lemma Chain.trans (h : Chain cap V n W) (g : Chain cap W k U) : Chain cap V (n+k) U := by
  induction g with
  | start => exact h
  | push b _ p ih => rw [← Nat.add_assoc]; exact ih.push b p
  | pad _ p ih => exact ih.pad (Nat.add_le_add_left p _)

lemma three {a b : ℝ} (ha : Small a) (hb : Small b) (hd : 1 ≤ d) (hc : d+30 ≤ cap)
    (u : Known V d (z a)) (v : Known V d (z b)) :
    ∃ W, Chain cap V 3 W ∧ Known W (d+30) (z a * z b) := by
  let A := auxBlock a ha
  let B := auxBlock b hb
  let C := mixBlock a b ha hb
  let X := grow V A
  let Y := grow X B
  have h : Chain cap V 1 X := .push A .start (fun i => (aux_ready ha u i).pad (by omega))
  have g : Chain cap V 2 Y :=
    h.push B (fun i => (aux_ready hb (v.mono h.le) i).pad (by omega))
  have r : C.ready Y (d+8) := mix_ready ha hb (u.mono g.le)
    (((aux_value V ha).mono (old X B)).pad hd) (v.mono g.le) ((aux_value X hb).pad hd)
  refine ⟨_,g.push C (fun i => (r i).pad (by omega)),?_⟩
  have e : C.u (2,2,true) = z a * z b := (product ha hb).2.1
  rw [← e]
  exact (Block.value r _).pad (by omega)

def Holds (V : Span) (d : ℕ) (S : Set ℂ) := ∀ x ∈ S, Known V d x

lemma Holds.mono (h : Holds V d S) (le : V ≤ W) (e : d ≤ k) : Holds W k S :=
  fun x hx => ((h x hx).mono le).pad e

lemma Builds.realize (h : Builds S n x) (init : Holds V d S) (hd : 1 ≤ d)
    (hc : d+10*n ≤ cap) :
    ∃ W, Chain cap V n W ∧ Known W (d+10*n) x := by
  induction h generalizing V d with
  | leaf hx => exact ⟨V,.start,init _ hx⟩
  | zero =>
    have e : z 0 = 1 := by apply Complex.ext <;> norm_num [z,circle]
    rw [e]
    exact ⟨V,.start,Known.one V _⟩
  | seed => exact ⟨V,.start,.fixed (seed_grid.1.mono hd),.fixed (seed_grid.2.mono hd)⟩
  | conj _ ih =>
    obtain ⟨W,g,u⟩ := ih init hd hc
    exact ⟨W,g,u.conjugate⟩
  | auxDir ha _ ih =>
    obtain ⟨W,g,u⟩ := ih init hd (by omega)
    exact ⟨_,g.push _ (fun i => (aux_ready ha u i).pad (by omega)),(aux_value W ha).pad (by omega)⟩
  | @productDir i j a b ha hb _ _ ih ik =>
    obtain ⟨W,g,u⟩ := ih init hd (by omega)
    obtain ⟨U,p,v⟩ := ik (d := d+10*i) (init.mono g.le (by omega)) (by omega) (by omega)
    obtain ⟨Y,r,t⟩ := three ha hb (by omega) (cap := cap) (by omega)
      ((u.mono p.le).pad (by omega : d+10*i ≤ d+10*i+10*j)) v
    exact ⟨Y,(g.trans p).trans r,t.pad (by omega)⟩
  | pad _ hk ih =>
    obtain ⟨W,g,u⟩ := ih init hd (by omega)
    exact ⟨W,g.pad hk,u.pad (by omega)⟩

lemma Steps.realize (h : Steps S n T) (init : Holds V d S) (hd : 1 ≤ d)
    (hc : d+10*n ≤ cap) :
    ∃ W, Chain cap V n W ∧ Holds W (d+10*n) T := by
  induction h with
  | start => exact ⟨V,.start,init⟩
  | save _ b ih =>
    obtain ⟨W,g,p⟩ := ih (by omega)
    obtain ⟨U,r,t⟩ := b.realize p (by omega) (cap := cap) (by omega)
    refine ⟨U,g.trans r,?_⟩
    rintro x (rfl|hx)
    · exact t.pad (by omega)
    exact (p.mono r.le (by omega)) x hx

def depth (n : ℕ) := 1+10*n
def sizeBound {ι : Type} [Fintype ι] (q : ι → SLP × Bool) := ∑ i, groupBound (q i).1.numGates

theorem chain_batch {ι : Type} [Fintype ι] (q : ι → SLP × Bool) :
    ∃ W, Chain (depth (sizeBound q)) ∅ (sizeBound q) W ∧
      ∀ i, Known W (depth (sizeBound q)) (z (phase (q i).1 (q i).2)) := by
  obtain ⟨T,g,t⟩ := schedule Finset.univ q ∅
  have start : Holds ∅ 1 ∅ := by simp [Holds]
  obtain ⟨W,c,p⟩ := g.realize start le_rfl le_rfl
  exact ⟨W,c,fun i => p _ (t i (Finset.mem_univ _))⟩

end Hull.Tensor
#print axioms Hull.Tensor.chain_batch
