import Conjunction
open ConnLean Schoenflies
open scoped Classical
noncomputable section
namespace Hull.Difference

def impossible : List Row := [(0,0,0,0,-1)]

def selected (N : ℕ) (w : List Bool) (i : ℕ) (c : Clause) :=
  c.zipIdx.filter (fun p => w.getD (N*i+p.2) false)

def chooseRows (N : ℕ) (w : List Bool) (p : Clause × ℕ) :=
  ((selected N w p.2 p.1).headD (impossible,0)).1

def flatten (N : ℕ) (w : List Bool) (cs : List Clause) :=
  cs.zipIdx.flatMap (chooseRows N w)

lemma zip_get {α : Type} {l : List α} {a : α} {i : ℕ} (h : (a,i) ∈ l.zipIdx) (b : α) :
    i < l.length ∧ l.getD i b = a ∧ a ∈ l := by
  have t := List.mem_zipIdx h
  have u : i < l.length := by simpa using t.2.1
  have e : a = l[i] := by simpa using t.2.2
  exact ⟨u,by rw [List.getD_eq_getElem _ _ u,e],e.symm ▸ List.getElem_mem u⟩

lemma in_zip {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, (a,i) ∈ l.zipIdx := by
  obtain ⟨i,u,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem u)⟩

variable {N : ℕ} {cs : List Clause} {v : ℕ → Plane} {w : List Bool}

lemma sound_choice (h : ∀ r ∈ flatten N w cs, holds v r) : all v cs := by
  intro c hc
  obtain ⟨i,hi⟩ := in_zip hc
  have u : ∀ r ∈ chooseRows N w (c,i), holds v r :=
    fun r hr => h r (List.mem_flatMap.mpr ⟨_,hi,hr⟩)
  simp only [chooseRows] at u
  cases e : selected N w i c with
  | nil => norm_num [e,impossible,holds] at u
  | cons p ps =>
    have g : p ∈ selected N w i c := by simp [e]
    exact ⟨p.1,(zip_get (List.mem_filter.mp g).1 []).2.2,by simpa [e] using u⟩

def flags (N : ℕ) (cs : List Clause) (v : ℕ → Plane) :=
  List.ofFn fun k : Fin (N^2) =>
    decide (∀ r ∈ (cs.getD (k.val/N) []).getD (k.val%N) [], holds v r)

lemma flag_iff {i j : ℕ} {c : Clause} {l : List Row}
    (a : cs.length ≤ N) (b : c.length ≤ N) (hi : (c,i) ∈ cs.zipIdx) (hj : (l,j) ∈ c.zipIdx) :
    (flags N cs v).getD (N*i+j) false = true ↔ ∀ r ∈ l, holds v r := by
  obtain ⟨h,e,_⟩ := zip_get hi []
  obtain ⟨g,f,_⟩ := zip_get hj []
  have t : N*i+j < N^2 := by
    rw [sq]
    exact lt_of_lt_of_le (show N*i+j < N*(i+1) by rw [Nat.mul_succ]; omega)
      (Nat.mul_le_mul_left N (by omega))
  rw [flags,List.getD_eq_getElem _ _ (by simp [t]),List.getElem_ofFn]
  simp only [Nat.mul_add_div (show 0 < N by omega),Nat.div_eq_of_lt (show j < N by omega),
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j < N by omega),e,f,decide_eq_true_eq]

lemma complete_choice (h : all v cs) (a : cs.length ≤ N) (b : ∀ c ∈ cs, c.length ≤ N) :
    ∀ r ∈ flatten N (flags N cs v) cs, holds v r := by
  intro r hr
  obtain ⟨⟨c,i⟩,hi,hr⟩ := List.mem_flatMap.mp hr
  have hc := (zip_get hi []).2.2
  obtain ⟨l,hl,ok⟩ := h c hc
  obtain ⟨j,hj⟩ := in_zip hl
  have chosen : (l,j) ∈ selected N (flags N cs v) i c :=
    List.mem_filter.mpr ⟨hj,(flag_iff a (b c hc) hi hj).mpr ok⟩
  simp only [chooseRows] at hr
  cases e : selected N (flags N cs v) i c with
  | nil => simp [e] at chosen
  | cons p ps =>
    have g : p ∈ selected N (flags N cs v) i c := by simp [e]
    obtain ⟨hp,hf⟩ := List.mem_filter.mp g
    exact (flag_iff a (b c hc) hi hp).mp hf r (by simpa [e] using hr)

end Hull.Difference
#print axioms Hull.Difference.complete_choice
#print axioms Hull.Difference.sound_choice
