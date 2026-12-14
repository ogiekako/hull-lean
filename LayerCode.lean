import WireCode
open ConnLean
noncomputable section
namespace Hull.Tensor.Local.Trace

def Ready (p : Trace) (C : SLP) (m k j : ℕ) :=
  ∀ i : Fin C.numGates, i.val < j →
    p.read (previous k C.numGates j i.val) (z (wire C m j i))

def part (C : SLP) (k j : ℕ) (s : Source) (t : ℕ) :=
  (List.range t).flatMap (writeAt C k j s)

lemma part_succ (C : SLP) (k j : ℕ) (s : Source) (t : ℕ) :
    part C k j s (t+1) = part C k j s t ++ writeAt C k j s t := by
  simp [part,List.range_succ]

lemma part_length (C : SLP) (k j : ℕ) (s : Source) (t : ℕ) :
    (part C k j s t).length = 7*t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [part_succ,List.length_append,ih,writeAt_length,Nat.mul_succ]

variable {C : SLP} {p : Trace} {m k j : ℕ} {s : Source}

theorem layerStep (hj : j ≤ m) (pos : p.n = cursor k C.numGates j 0)
    (hs : p.read s (z (unitAt m j))) (v : Ready p C m k j) :
    ∃ q, p.Adds (part C k j s C.numGates) q ∧ Ready q C m k (j+1) := by
  have aux (t : ℕ) (ht : t ≤ C.numGates) :
      ∃ q, p.Adds (part C k j s t) q ∧ ∀ i : Fin C.numGates, i.val < t → i.val ≤ j →
        q.read (previous k C.numGates (j+1) i.val) (z (wire C m (j+1) i)) := by
    induction t with
    | zero => exact ⟨p,Adds.nil p,fun i h => by omega⟩
    | succ t ih =>
      obtain ⟨r,h,w⟩ := ih (by omega)
      have e : r.n = cursor k C.numGates j t := by
        rw [h.length,part_length,pos]; unfold cursor; omega
      have next : ∃ q, r.Adds (writeAt C k j s t) q ∧ (t ≤ j →
          q.read (previous k C.numGates (j+1) t) (z (wire C m (j+1) ⟨t,ht⟩))) := by
        unfold writeAt
        dsimp only
        rw [← e]
        split
        next lt =>
          obtain ⟨q,g,l⟩ := writeWire C hj (h.keep hs) (previous k C.numGates j)
            (fun i b => h.keep (v i b)) ⟨t,ht⟩ lt
          have eq : previous k C.numGates (j+1) t = reg (r.n+7) := by
            rw [e]; rfl
          exact ⟨q,g,fun _ => eq.symm ▸ l⟩
        next lt =>
          obtain ⟨q,g,_⟩ := writeZero hj (h.keep hs)
          exact ⟨q,g,fun b => (lt b).elim⟩
      obtain ⟨q,g,l⟩ := next
      rw [part_succ]
      refine ⟨q,h.trans g,fun i hi b => ?_⟩
      by_cases u : i.val = t
      · obtain rfl : i = ⟨t,ht⟩ := Fin.ext u
        exact l b
      exact g.keep (w i (by omega) b)
  obtain ⟨q,g,l⟩ := aux _ le_rfl
  exact ⟨q,g,fun i b => l i i.isLt (by omega)⟩

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.layerStep
