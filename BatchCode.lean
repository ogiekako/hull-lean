import QueryCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace
open SLPInput

def dummy : Query := (⟨1,by decide,fun _ => .zero,0⟩,false)

def before (l : List Query) (i : ℕ) := ((l.take i).map cost).sum

def commands (l : List Query) (t : ℕ) :=
  (List.range t).flatMap fun i => oneCode (before l i) (l.getD i dummy)

def destination (l : List Query) (i : ℕ) := reg (before l (i+1))

def generate (l : List Query) : Program :=
  (commands l l.length,(List.range l.length).map (destination l))

lemma before_succ (l : List Query) {i : ℕ} (h : i < l.length) :
    before l (i+1) = before l i + cost l[i] := by
  unfold before
  rw [List.take_succ_eq_append_getElem h,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

lemma runPrefix (l : List Query) (t : ℕ) (ht : t ≤ l.length) :
    ∃ p : Trace, p.n = before l t ∧ p.code = commands l t ∧
      ∀ i : Fin l.length, i.val < t → p.read (destination l i.val) (z (Calibration.query l.get i)) := by
  induction t with
  | zero => exact ⟨empty,rfl,rfl,fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨p,e,f,w⟩ := ih (by omega)
    have lt : t < l.length := ht
    obtain ⟨r,h,v⟩ := queryStep p l[t]
    have len := h.length
    have code := h.code
    rw [e] at v h
    refine ⟨r,?_,?_,fun i hi => ?_⟩
    · rw [len,one_length,e,before_succ l lt]
    · rw [code,f,e]
      simp [commands,List.range_succ,List.getElem?_eq_getElem lt]
    by_cases b : i.val = t
    · obtain rfl : i = ⟨t,lt⟩ := Fin.ext b
      unfold destination
      dsimp only
      rw [before_succ l lt]
      exact v
    exact h.keep (w i (by omega))

theorem realize (l : List Query) : ∃ w : Realization l.get, w.data = generate l := by
  obtain ⟨p,_,f,w⟩ := runPrefix l l.length le_rfl
  refine ⟨⟨p.n,p.cmd,fun i => destination l i.val,p.x,p.y,p.run,fun i => (w i i.isLt).2⟩,?_⟩
  apply Prod.ext
  · exact f
  change List.ofFn (fun i : Fin l.length => destination l i.val) = _
  rw [List.ofFn_eq_map]
  change (List.finRange l.length).map (destination l ∘ Fin.val) =
    (List.range l.length).map (destination l)
  rw [← List.map_map]
  simp

theorem batch_of_generate (h : PolyTM batchCode encProgram generate) :
    Reduces batchCheck intCBP := by
  choose w hw using realize
  exact reduce_batch w (PolyTM.of_eq (fun l => (hw l).symm) h)

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.batch_of_generate
