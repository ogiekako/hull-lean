import DifferenceSide
open ConnLean Schoenflies
noncomputable section
namespace Hull.Difference

def full {n : ℕ} (v : Fin n → Plane) (i : ℕ) :=
  if h : i < n then v ⟨i,h⟩ else 0

lemma full_apply {n : ℕ} (v : Fin n → Plane) (i : Fin n) : full v i.val = v i :=
  dif_pos i.isLt

lemma full_box {n : ℕ} {v : Fin n → Plane} {L : ℝ} (h : 0 ≤ L)
    (b : ∀ i, Walk.Box L (v i)) (i : ℕ) : Walk.Box L (full v i) := by
  unfold full
  split
  · exact b _
  intro k; simpa using h

lemma encode_points {d : ConnInstance} (t : Fin d.n → Plane) (p q : Walk.ChainOf d)
    {L : ℝ} (h : 0 ≤ L) (b : ∀ i, Walk.Box L (t i)) (a : ∀ i, Walk.Box L (p i) ∧ Walk.Box L (q i)) :
    ∃ w : ℕ → Plane, (∀ i, Walk.Box L (w i)) ∧ T d w = t ∧ P d w = p ∧ Q d w = q := by
  let w := fun i : ℕ => if i%3 = 0 then full t (i/3) else
    if i%3 = 1 then full p (i/3) else full q (i/3)
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i
    unfold w
    split
    · exact full_box h b _
    split
    · exact full_box h (fun i => (a i).1) _
    exact full_box h (fun i => (a i).2) _
  · funext i
    change w (anchor i.val) = _
    simp [w,anchor,full_apply]
  · funext i
    change w (top i.val) = _
    rw [show w (top i.val) = full p i.val by unfold w top; split_ifs <;> first | omega | congr 1; omega]
    exact full_apply p i
  funext i
  change w (bot i.val) = _
  rw [show w (bot i.val) = full q i.val by unfold w bot; split_ifs <;> first | omega | congr 1; omega]
  exact full_apply q i

variable {f : Family}

def build (x : Input f) : Data :=
  (separate x.data ++ cover x.data,links (count x.data),x.budget)

theorem build_iff (x : Input f) : Yes .translation .perimeter x ↔ yes (build x) := by
  rw [Walk.bounded_iff]
  have both (w : ℕ → Plane) : all w (separate x.data ++ cover x.data) ↔
      all w (separate x.data) ∧ all w (cover x.data) := by simp only [all,List.forall_mem_append]
  simp only [yes,build,both,separate_iff,cover_iff,links_eq,motion]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨t,p,q,b,a,r,g,l⟩
    obtain ⟨w,u,e,i,j⟩ := encode_points t p q (by exact_mod_cast h) b a
    exact ⟨w,u,by rw [e,i,j]; exact ⟨r,g⟩,by rw [i,j]; exact l⟩
  rintro ⟨w,u,⟨r,g⟩,l⟩
  exact ⟨T x.data w,P x.data w,Q x.data w,fun _ => u _,fun _ => ⟨u _,u _⟩,r,g,l⟩

end Hull.Difference
#print axioms Hull.Difference.build_iff
