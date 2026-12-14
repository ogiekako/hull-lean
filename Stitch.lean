import Routing
noncomputable section
namespace Hull.Tensor.Local

/-- A coefficient depends on one instruction and three address comparisons. -/
def entry (d : Cmd) (i : ℕ) (k : Kind) (r : Row k) (j : ℕ) (l : Kind) : Col l → ℂ :=
  let f := line d.mode k r
  (route f.x d.x j l + route f.y d.y j l) +
    if i = j then localCol d.mode k r l else 0

lemma entry_box (d : Cmd) (i : ℕ) (k : Kind) (r : Row k) (j : ℕ) (l : Kind) (t : Col l) :
    Box 9 (entry d i k r j l t) := by
  have h := line_good d.mode k r
  simp only [entry,Pi.add_apply]
  apply Box_add (Box_add (route_good _ h.2.1 _ _ _ _) (route_good _ h.2.2.1 _ _ _ _))
  split
  · exact (local_good _ _ _ _ _).mono (by decide)
  exact zero_box _

variable {n : ℕ} {c : Fin n → Cmd} {a b : Fin n → ℝ}

lemma Runs.future (h : Runs c a b) (i : Fin n) (k : Kind) (r : Row k)
    (j : Fin n) (l : Kind) (le : i ≤ j) :
    entry (c i) i.val k r j.val l =
      if i = j then localCol (c i).mode k r l else 0 := by
  have x := (h.earlierX i).trans (show i.val ≤ j.val from le)
  have y := (h.earlierY i).trans (show i.val ≤ j.val from le)
  simp only [entry,route_zero _ x,route_zero _ y,zero_add,Fin.val_inj]

lemma Runs.diagonal (h : Runs c a b) (i : Fin n) (k : Kind) (r : Row k) :
    entry (c i) i.val k r i.val k = diag k r := by
  rw [h.future _ _ _ _ _ le_rfl,if_pos rfl,Local.diagonal]

lemma Runs.triangular (h : Runs c a b) (i : Fin n) (k : Kind) (r : Row k)
    (j : Fin n) (l : Kind) (lt : k.val + 4*i.val < l.val + 4*j.val) :
    entry (c i) i.val k r j.val l = 0 := by
  rw [h.future _ _ _ _ _ (by omega)]
  split
  next e => subst j; exact later (c i).mode k r l (Nat.lt_of_add_lt_add_right lt)
  rfl

lemma single_local (c : Fin n → Cmd) (a b : Fin n → ℝ) (i : Fin n) (k : Kind) (r : Row k) :
    applyCols c a b (fun j l => if i.val = j.val then localCol (c i).mode k r l else 0) =
      ∑ l, dot (localCol (c i).mode k r l) (val (c i).mode (a i) (b i) l) := by
  rw [applyCols,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Fin.val_inj,Ne.symm h,dot_zero]
  simp

lemma Runs.eval (h : Runs c a b) (i : Fin n) (k : Kind) (r : Row k) :
    (line (c i).mode k r).a +
      applyCols c a b (fun j => entry (c i) i.val k r j.val) = unit (a i) (b i) k r := by
  let f := line (c i).mode k r
  unfold entry
  rw [apply_add,apply_add,apply_route,apply_route,h.readX,h.readY,single_local,Fin.sum_univ_four]
  have t := eval_line (c i).mode (a i) (b i) k r
  change f.a + (dot f.x (disp (z (a i))) + dot f.y (disp (z (b i))) +
    (dot f.h (disp (aux (a i))) + dot f.g (disp (aux (b i))) + dot f.t (data (a i) (b i)) +
      dot (endCol k r) (disp (result (c i).mode (a i) (b i))))) = _
  rw [← t]
  unfold Line.eval
  dsimp only [f]
  abel

end Hull.Tensor.Local
#print axioms Hull.Tensor.Local.Runs.eval
#print axioms Hull.Tensor.Local.Runs.triangular
