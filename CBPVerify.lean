import CBPQuery
import WireSLP
import WireWitness
open ConnLean
noncomputable section
namespace Hull.Rel

/-! The verifier: the witness is a gate list `W`; it asks whether each query
    circuit `W ++ q` is positive, with the expected answer attached. -/

variable (p : IntCBP)

def answers (W : List G) : List (SLP × Bool) := (queries p).map fun q => (mk (W ++ q.1), q.2)

lemma rest_flag : ∀ q ∈ rest p, q.2 = false := by
  intro q m
  simp only [rest,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false] at m
  rcases m with ⟨j,_,rfl | rfl⟩ | rfl | rfl <;> rfl

lemma answer_iff (W q : List G) (b : Bool) :
    (transcript posSLP).accepts ((mk (W ++ q), b) : SLP × Bool) ↔
      (0 < (run (run [] W) q).headD 0 ↔ b = true) := by
  simp only [transcript,posSLP,PosSLP.Accepted,mk_eval,run_append]

theorem answers_iff (W : List G) :
    (∀ a ∈ answers p W, (transcript posSLP).accepts a) ↔
      0 < dd (run [] W) ∧ p.accept (zS p (run [] W)) (lS p (run [] W)) := by
  simp only [answers,List.forall_mem_map,queries,List.forall_mem_cons,answer_iff,run_nil,
    iff_true]
  have e : (run [] W).headD 0 = dd (run [] W) := by rw [dd,getD_zero]
  rw [e]
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨hd,(checks_iff p _ hd).mp fun q m => ?_⟩
    have := h q m
    rw [rest_flag p q m] at this
    simpa using this
  · rintro ⟨hd,a⟩
    refine ⟨hd,fun q m => ?_⟩
    rw [rest_flag p q m]
    simpa using (checks_iff p _ hd).mpr a q m

theorem answers_sound (W : List G) (h : ∀ a ∈ answers p W, (transcript posSLP).accepts a) :
    p.yes :=
  p.accept_sound ((answers_iff p W).mp h).2

theorem answers_complete (hy : p.yes) : ∃ W : List G,
    W.length ≤ 4 * p.budget + 2 + (3 * p.cols + 1) * (3 * p.cols + 1) ∧
    (∀ g ∈ W, Small W.length g) ∧ ∀ a ∈ answers p W, (transcript posSLP).accepts a := by
  obtain ⟨y,l,⟨k,hk,U,path,sub⟩,ok⟩ := p.circuit_iff.mp hy
  obtain ⟨vs,h,len,h0,h1,rep⟩ := path_rep path
  let t : ℕ → ℝ := fun q => if hq : q < p.cols then l ⟨q,hq⟩ else
    if hr : (q - p.cols) / 2 < p.cols then (if (q - p.cols) % 2 = 0 then (y ⟨_,hr⟩).re else (y ⟨_,hr⟩).im) else 0
  have ht : ∀ q < 3*p.cols, Rep vs (t q) := by
    intro q hq
    apply rep; apply sub
    simp only [t]
    split_ifs with a b c
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨_,Set.mem_insert _ _⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨_,Set.mem_insert_of_mem _ rfl⟩)
    · omega
  obtain ⟨vs',r,len',pos,tl⟩ := tail_rep h h0 h1 (3*p.cols) t ht
  obtain ⟨W,rfl,hs⟩ := r
  have hS : run [] W = (fwd W).reverse := by simp [fwd]
  refine ⟨W,?_,hs,(answers_iff p W).mpr ⟨?_,?_⟩⟩
  · rw [fwd_length] at len'; omega
  · rw [hS]; exact pos
  have ez : zS p (run [] W) = y := by
    funext j
    have hX := tl (p.cols+2*j) (by omega)
    have hY := tl (p.cols+2*j+1) (by omega)
    have fj : (⟨(p.cols+2*j-p.cols)/2,by omega⟩ : Fin p.cols) = j := Fin.ext (by simp only; omega)
    have fj' : (⟨(p.cols+2*j+1-p.cols)/2,by omega⟩ : Fin p.cols) = j := Fin.ext (by simp only; omega)
    simp only [t,dif_neg (show ¬ p.cols+2*j < p.cols by omega),dif_pos (show (p.cols+2*j-p.cols)/2 < p.cols by omega),
      dif_pos (show (p.cols+2*j+1-p.cols)/2 < p.cols by omega),dif_neg (show ¬ p.cols+2*j+1 < p.cols by omega),
      if_pos (show (p.cols+2*j-p.cols) % 2 = 0 by omega),if_neg (show ¬ (p.cols+2*j+1-p.cols) % 2 = 0 by omega),
      fj,fj'] at hX hY
    apply Complex.ext
    · simp only [zS,vv,dd,hS,hX]
      congr 3; omega
    · simp only [zS,vv,dd,hS,hY]
      congr 3; omega
  have el : lS p (run [] W) = l := by
    funext j
    have hL := tl j (by omega)
    simp only [t,dif_pos j.2] at hL
    simp only [lS,lv,dd,hS,hL]
  rw [ez,el]; exact ok

end Hull.Rel
#print axioms Hull.Rel.answers_sound
#print axioms Hull.Rel.answers_complete
