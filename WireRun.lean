import WireRows
import WitnessDepth
noncomputable section
namespace Hull.IntCBP
open Newton Wire

variable {p : IntCBP} {δ : ℝ} {d : Fin p.cols → ℝ} {y : p.Data} {S : Set ℝ}
    {b n : ℕ}

def weightSize (b k : ℕ) := 12+10*b+k*11+2
def stepSize (r c b k : ℕ) :=
  c*weightSize b k + solveSize (c*2) (Available.cost r c) + c*4

lemma weight_cost (hd : δ ∈ S) (hy : values y ⊆ S) (hn : n ≤ 2^b) (k : ℕ) (i) :
    Wire.Cost S (weightSize b k) (p.weights δ n k y i) :=
  (Wire.Cost.root ((PairCost.free hy i).norm_sq.add (Wire.Cost.free hd).sq)
    (Wire.Cost.seed hn _) k).inv

namespace Available
variable (a : p.Available δ d S)
include a

lemma update_cost (hd : 0 < δ) (hy : values y ⊆ S) (hn : n ≤ 2^b)
    (k : ℕ) (s : Finset p.Axes) :
    Builds S (stepSize p.rows p.cols b k) (values (p.update δ d n k s y)) := by
  let w := p.weights δ n k y
  let T := S ∪ Set.range w
  have st : S ⊆ T := Set.subset_union_left
  have cw := Wire.Cost.family (weight_cost a.smooth hy hn k)
  have sol := ((a.extend st).system hd (hy.trans st)
    (show Set.range w ⊆ T from Set.subset_union_right)).solve s
  have c := cw.then_union sol
  let u := p.correction δ d n k s y
  let U := S ∪ (Set.range w ∪ Set.range u)
  have su : S ⊆ U := Set.subset_union_left
  have hu : Set.range u ⊆ U := Set.subset_union_right.trans Set.subset_union_right
  have e := PairCost.family (fun i => (PairCost.free (hy.trans su) i).add
    ((a.extend su).dir_cost hu i))
  have t := (c.then_union e).mono le_rfl Set.subset_union_right
  simp only [Axes,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at t
  exact t

lemma run_cost (hd : 0 < δ) (hn : n ≤ 2^b) (k : ℕ) (l : List (Finset p.Axes))
    {m : ℕ} (start : Builds S m (values y)) :
    Builds S (m+l.length*(k*stepSize p.rows p.cols b k)) (values (p.run δ d n k l y)) := by
  apply Builds.fold values (fun t s => (p.update δ d n k s)^[k] t) _ l start
  intro t s
  have base : Builds (S ∪ values t) 0 (values t) := Builds.free Set.subset_union_right
  have h := Builds.iterate values (p.update δ d n k s)
    (fun u => (a.extend (Set.subset_union_left.trans Set.subset_union_left)).update_cost
      hd (y:=u) Set.subset_union_right hn k s) k base
  rwa [zero_add] at h

def startSize (c q : ℕ) := c*(2*(20+8*q))

lemma start_cost {q : ℕ} {f : p.Axes → ℕ} (hf : ∀ i, f i ≤ 4*2^q) :
    Builds S (startSize p.cols q) (values (p.initialPoint d q f)) := by
  have t (i) : Wire.Cost S (19+8*q) ((f i:ℝ)/2^q - 2) := by
    have l : f i ≤ 2^(2+q) := by rw [pow_add]; exact hf i
    exact (((Wire.Cost.nat l).div (Wire.Cost.pow_two_bits Nat.lt_two_pow_self.le)).sub
      Wire.Cost.two).mono (by omega)
  have v (i) : PairCost S (20+8*q) (p.initialPoint d q f i) := by
    have u : PairCost S (19+8*q) (p.pair i (fun j => (f j:ℝ)/2^q - 2)) :=
      ⟨t (i,false),t (i,true)⟩
    exact (PairCost.smul (Wire.Cost.free (a.scales ⟨i,rfl⟩)) u).mono (by omega)
  simpa only [Fintype.card_fin,startSize,two_mul] using PairCost.family v

end Available
end Hull.IntCBP
#print axioms Hull.IntCBP.Available.run_cost
#print axioms Hull.IntCBP.Available.start_cost
