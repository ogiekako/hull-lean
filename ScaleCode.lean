import Macro
noncomputable section
namespace Hull.Tensor.Local.Trace

def seed : Cmd := ⟨.seed,reg 0,reg 0⟩
def atScale (k j : ℕ) := k+1+6*j
def scales (k t : ℕ) := seed :: (List.range t).flatMap fun j =>
  let i := atScale k j
  mixer i (reg i) (reg i)

lemma scales_succ (k t : ℕ) : scales k (t+1) =
    scales k t ++ mixer (atScale k t) (reg (atScale k t)) (reg (atScale k t)) := by
  simp [scales,List.range_succ]

lemma scales_length (k t : ℕ) : (scales k t).length = 1+6*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [scales_succ,List.length_append,ih,show (mixer _ _ _).length = 6 from rfl]
    omega

theorem scalesStep (p : Trace) (t : ℕ) :
    ∃ q, p.Adds (scales p.n t) q ∧ ∀ j ≤ t, q.read (reg (atScale p.n j)) (z (scale j)) := by
  induction t with
  | zero =>
    obtain ⟨q,h,v⟩ := p.step seed smallZero smallZero p.zero p.zero
    refine ⟨q,h,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact v
  | succ t ih =>
    obtain ⟨r,h,v⟩ := ih
    have e : r.n = atScale p.n t := by rw [h.length,scales_length]; unfold atScale; omega
    have b : |scale t| ≤ radius := by
      rw [abs_of_pos (scale_range t).1]
      exact (scale_range t).2.trans (by norm_num [radius])
    obtain ⟨q,g,w⟩ := mixStep (v t le_rfl) (v t le_rfl) b b
    rw [e] at g w
    rw [scales_succ]
    refine ⟨q,h.trans g,fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · rw [show atScale p.n (t+1) = atScale p.n t + 6 by unfold atScale; omega]
      exact w
    exact g.keep (v j (by omega))

end Hull.Tensor.Local.Trace
#print axioms Hull.Tensor.Local.Trace.scalesStep
