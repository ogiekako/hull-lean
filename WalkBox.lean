import WalkExact
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

def Box (L : ℝ) (x : Plane) := ∀ i, |x i| ≤ L
def recenter {n : ℕ} (p : Chain n) (o : Plane) : Chain n := fun i => p i-o

variable {n : ℕ} {p q : Chain n} {L : ℝ}

lemma coordinate_length (p : Chain n) (i : Fin (n+1)) (k : Fin 2) :
    |p i k - p 0 k| ≤ ∑ j : Fin n, ‖p j.castSucc - p j.succ‖ := by
  apply le_trans (le_add_of_nonneg_right (abs_nonneg _)) ((peak (fun j => p j k) i).trans ?_)
  exact Finset.sum_le_sum fun j _ => by
    simpa only [Real.norm_eq_abs,PiLp.sub_apply] using PiLp.norm_apply_le (p j.castSucc - p j.succ) k

lemma box_pair (h : length p q ≤ L) (i : Fin (n+1)) :
    Box L (p i-p 0) ∧ Box L (q i-p 0) := by
  simp only [length,vec,Fintype.sum_sum_type,Fintype.sum_bool,ends] at h
  have nn (c : Chain n) : 0 ≤ ∑ j : Fin n, ‖c j.castSucc - c j.succ‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have a := norm_nonneg (p (Fin.last n)-q (Fin.last n))
  constructor <;> intro k <;> rw [PiLp.sub_apply]
  · linarith [coordinate_length p i k,nn q,norm_nonneg (p 0-q 0)]
  have t := PiLp.norm_apply_le (p 0-q 0) k
  rw [Real.norm_eq_abs,PiLp.sub_apply,abs_sub_comm] at t
  linarith [abs_sub_le (q i k) (q 0 k) (p 0 k),coordinate_length q i k,nn p]

lemma Below.shift {x y : Plane} (h : Below x y) (o : Plane) : Below (x-o) (y-o) :=
  ⟨by simp [h.1],by simp only [PiLp.sub_apply]; linarith [h.2]⟩

lemma bracket_box {x y z : Plane} (a : Below x y) (b : Below y z) (hx : Box L x) (hz : Box L z) :
    Box L y := by
  intro k
  fin_cases k
  · exact a.1 ▸ hx 0
  exact abs_le.mpr ⟨(abs_le.mp (hx 1)).1.trans a.2,b.2.trans (abs_le.mp (hz 1)).2⟩

lemma length_shift (p q : Chain n) (o : Plane) :
    length (recenter p o) (recenter q o) = length p q := by
  have e (i : Link n) : vec (recenter p o) (recenter q o) i = vec p q i := by
    rcases i with (i|i)|(_|_) <;> simp [vec,ends,recenter]
  simp only [length,e]

end Hull.Walk
#print axioms Hull.Walk.box_pair
