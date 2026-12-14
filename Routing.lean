import Template
open scoped ComplexConjugate
noncomputable section
namespace Hull.Tensor.Local

/-- Address 0 denotes the fixed direction 1. Instruction i writes address i+1.
    A false orientation reads the conjugate. -/
abbrev Source := ℕ × Bool

structure Cmd where
  mode : Mode
  x : Source
  y : Source

variable {n : ℕ}

def fetch (w : Fin n → ℂ) (s : Source) :=
  if h : 0 < s.1 ∧ s.1 ≤ n then twist s.2 (w ⟨s.1-1,by omega⟩) else (1 : ℂ)

lemma fetch_at (w : Fin n → ℂ) (i : Fin n) (b : Bool) :
    fetch w (i.val+1,b) = twist b (w i) := by
  simp [fetch,show i.val+1 ≤ n from i.isLt]

lemma fetch_zero (w : Fin n → ℂ) (b : Bool) : fetch w (0,b) = 1 := by simp [fetch]

def wires (c : Fin n → Cmd) (a b : Fin n → ℝ) (i : Fin n) :=
  result (c i).mode (a i) (b i)

structure Runs (c : Fin n → Cmd) (a b : Fin n → ℝ) : Prop where
  smallX : ∀ i, Small (a i)
  smallY : ∀ i, Small (b i)
  earlierX : ∀ i, (c i).x.1 ≤ i.val
  earlierY : ∀ i, (c i).y.1 ≤ i.val
  readX : ∀ i, fetch (wires c a b) (c i).x = z (a i)
  readY : ∀ i, fetch (wires c a b) (c i).y = z (b i)

/-- Negating the imaginary column implements conjugation with no extra register. -/
def orient (u : Pair → ℂ) (b : Bool) : Pair → ℂ := ![u 0, if b then u 1 else -u 1]

lemma orient_dot (u : Pair → ℂ) (b : Bool) (v : ℂ) :
    dot (orient u b) (disp v) = dot u (disp (twist b v)) := by
  cases b <;> simp [orient,disp,dot,twist,Fin.sum_univ_succ]

def route (u : Pair → ℂ) (s : Source) (j : ℕ) : ∀ l, Col l → ℂ :=
  four (β := fun l => Col l → ℂ) 0 0 0 (if s.1 = j+1 then orient u s.2 else 0)

lemma route_zero (u : Pair → ℂ) {s : Source} {j : ℕ} (h : s.1 ≤ j) (l : Kind) :
    route u s j l = 0 := by
  fin_cases l
  · rfl
  · rfl
  · rfl
  exact if_neg (show s.1 ≠ j+1 by omega)

lemma route_good (u : Pair → ℂ) (hu : ∀ i, Box 7 (u i)) (s : Source) (j : ℕ)
    (l : Kind) (t : Col l) : Box 7 (route u s j l t) := by
  fin_cases l
  · exact zero_box _
  · exact zero_box _
  · exact zero_box _
  change Box _ ((if s.1 = j+1 then orient u s.2 else 0) t)
  split
  · change Box _ (orient u s.2 (show Pair from t))
    have f (p : Pair) : Box 7 (orient u s.2 p) := by
      fin_cases p
      · exact hu 0
      · change Box 7 (if s.2 then u 1 else -u 1)
        split
        · exact hu 1
        exact Box_neg (hu 1)
    exact f _
  exact zero_box _

def applyCols (c : Fin n → Cmd) (a b : Fin n → ℝ)
    (f : Fin n → ∀ k, Col k → ℂ) :=
  ∑ j, ∑ k, dot (f j k) (val (c j).mode (a j) (b j) k)

variable (c : Fin n → Cmd) (a b : Fin n → ℝ)

lemma apply_add (f g : Fin n → ∀ k, Col k → ℂ) :
    applyCols c a b (fun j k => f j k + g j k) = applyCols c a b f + applyCols c a b g := by
  simp only [applyCols,dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma apply_route (u : Pair → ℂ) (s : Source) :
    applyCols c a b (fun j => route u s j.val) =
      dot u (disp (fetch (wires c a b) s)) := by
  have t (j : Fin n) :
      (∑ k, dot (route u s j.val k) (val (c j).mode (a j) (b j) k)) =
      if s.1 = j.val+1 then dot u (disp (twist s.2 (wires c a b j))) else 0 := by
    rw [Fin.sum_univ_four]
    change dot (0 : Pair → ℂ) _ + dot (0 : Pair → ℂ) _ + dot (0 : Mixed → ℂ) _ +
      dot (if s.1 = j.val+1 then orient u s.2 else 0) (disp (wires c a b j)) = _
    split <;> simp [dot_zero,orient_dot]
  simp only [applyCols,t]
  unfold fetch
  split
  next h =>
    let j : Fin n := ⟨s.1-1,by omega⟩
    rw [Finset.sum_eq_single j,if_pos (by unfold j; simp; omega)]
    · intro k _ ne; exact if_neg (by intro he; apply ne; apply Fin.ext; change k.val = s.1-1; omega)
    simp
  next h =>
    rw [Finset.sum_eq_zero (fun j _ => if_neg (show s.1 ≠ j.val+1 by omega))]
    simp [dot,disp,Fin.sum_univ_succ]

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.apply_route
