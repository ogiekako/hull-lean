import WireComplex
import WireSolve
import CBPWeights
open scoped RealInnerProductSpace
noncomputable section
namespace Hull.IntCBP
open Newton Wire

variable {p : IntCBP} {δ : ℝ} {d w : Fin p.cols → ℝ} {y : p.Data} {S T : Set ℝ}

structure Available (p : IntCBP) (δ : ℝ) (d : Fin p.cols → ℝ) (S : Set ℝ) : Prop where
  smooth : δ ∈ S
  scales : Set.range d ⊆ S
  mat : ∀ i j, PairCost S 0 (p.mat i j).toComplex
  rhs : ∀ i, PairCost S 0 (p.rhs i).toComplex

namespace Available
variable (a : p.Available δ d S)
include a

lemma extend (h : S ⊆ T) : p.Available δ d T :=
  ⟨h a.smooth,a.scales.trans h,fun i j => (a.mat i j).extend h,fun i => (a.rhs i).extend h⟩

lemma dir_cost {x : Vec p.Axes} (h : Set.range x ⊆ S) (j) :
    PairCost S 1 (p.dir d j x) :=
  PairCost.smul (Cost.free (a.scales ⟨j,rfl⟩)) (x:=p.pair j x)
    (m:=0) ⟨Cost.free (h ⟨(j,false),rfl⟩),Cost.free (h ⟨(j,true),rfl⟩)⟩

lemma row_cost {x : Vec p.Axes} (h : Set.range x ⊆ S) (i) :
    PairCost S (1+p.cols*6) (p.rowMap d i x) := by
  simp only [rowMap,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [Fintype.card_fin] using PairCost.sum fun j => (a.mat i j).mul (a.dir_cost h j)

lemma error_cost (hy : values y ⊆ S) (i) :
    PairCost S (1+p.cols*4+1) (p.error y i) := by
  simpa only [error,Fintype.card_fin] using
    (PairCost.sum fun j => (a.mat i j).mul (PairCost.free hy j)).sub (a.rhs i)

lemma projected_cost (hd : 0 < δ) (hy : values y ⊆ S)
    {x t : Vec p.Axes} (hx : Set.range x ⊆ S) (ht : Set.range t ⊆ S) (i) :
    Wire.Cost S 25 (gramForm ((perp (lift (y i) δ)).comp (p.motion d i)) x t) := by
  change Wire.Cost S 25 ⟪perp (lift (y i) δ) (lift (p.dir d i x) 0),
    perp (lift (y i) δ) (lift (p.dir d i t) 0)⟫
  rw [perp_pair (hd.trans_le (lift_lower _ hd)),lift_pair,lift_pair,lift_pair,lift_sq]
  have u := a.dir_cost hx i
  have v := a.dir_cost ht i
  have c := PairCost.free hy i
  exact (u.dot v).sub (((c.dot u).mul (c.dot v)).div
    (c.norm_sq.add (Cost.free a.smooth).sq)) |>.mono (by decide)

def cost (r c : ℕ) := 8+r*(11+24*c)+c*27

lemma form_cost (hd : 0 < δ) (hy : values y ⊆ S) (hw : Set.range w ⊆ S)
    {x t : Vec p.Axes} (hx : Set.range x ⊆ S) (ht : Set.range t ⊆ S) :
    Wire.Cost S (cost p.rows p.cols) (p.formAt δ d w y x t) := by
  simp only [formAt,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  have r := Wire.Cost.sum fun i => ((a.row_cost hx i).dot (a.row_cost ht i)).mono
    (show _ ≤ 10+24*p.cols by omega)
  have c := Wire.Cost.sum fun i => (Wire.Cost.free (hw ⟨i,rfl⟩)).mul
    (a.projected_cost hd hy hx ht i)
  have u := (((Wire.Cost.two).div (Wire.Cost.free a.smooth)).mul r).add c
  simp only [Fintype.card_fin] at u
  exact u.mono (by unfold cost; rw [show 10+24*p.cols+1 = 11+24*p.cols by omega]; omega)

lemma force_cost (hy : values y ⊆ S) (hw : Set.range w ⊆ S)
    {x : Vec p.Axes} (hx : Set.range x ⊆ S) :
    Wire.Cost S (cost p.rows p.cols) (p.forceAt δ d w y x) := by
  simp only [forceAt,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,smul_eq_mul]
  have r := Wire.Cost.sum fun i => ((a.error_cost hy i).dot (a.row_cost hx i)).mono
    (show _ ≤ 10+24*p.cols by omega)
  have t (i) : Wire.Cost S 25 ((innerₗ Block (lift (y i) δ)) (p.motion d i x)) := by
    change Wire.Cost S 25 ⟪lift (y i) δ,lift (p.dir d i x) 0⟫
    rw [lift_pair]
    exact ((PairCost.free hy i).dot (a.dir_cost hx i)).mono (by decide)
  have c := Wire.Cost.sum fun i => (Wire.Cost.free (hw ⟨i,rfl⟩)).mul (t i)
  have u := c.add (((Wire.Cost.two).div (Wire.Cost.free a.smooth)).mul r)
  simp only [Fintype.card_fin] at u
  exact u.mono (by unfold cost; rw [show 10+24*p.cols+1 = 11+24*p.cols by omega]; omega)

theorem system (hd : 0 < δ) (hy : values y ⊆ S) (hw : Set.range w ⊆ S) :
    SystemCost S (cost p.rows p.cols) (p.formAt δ d w y) (p.forceAt δ d w y) :=
  ⟨fun _ h _ _ => (a.extend h).form_cost hd (hy.trans h) (hw.trans h),
   fun _ h _ => (a.extend h).force_cost (hy.trans h) (hw.trans h)⟩

end Available
end Hull.IntCBP
#print axioms Hull.IntCBP.Available.system
