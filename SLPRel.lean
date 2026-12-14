import Hull
open ConnLean
namespace Hull.Rel

/-- A gate `(tag, dx, dy)` reads the wires `dx` and `dy` steps back.
    Tags 0 and 1 are constants, 2 adds, 3 subtracts and the rest multiply.
    A distance 0 or one reaching before the first gate reads 0. -/
abbrev G := ℕ × ℕ × ℕ

def rd (s : List ℤ) (d : ℕ) : ℤ := if d = 0 then 0 else s.getD (d-1) 0

def val (g : G) (s : List ℤ) : ℤ :=
  if g.1 = 0 then 0 else if g.1 = 1 then 1 else
  if g.1 = 2 then rd s g.2.1 + rd s g.2.2 else
  if g.1 = 3 then rd s g.2.1 - rd s g.2.2 else rd s g.2.1 * rd s g.2.2

/-- The wires computed so far, the latest first. -/
def run (s : List ℤ) (l : List G) : List ℤ := l.foldl (fun s g => val g s :: s) s

@[simp] lemma run_nil (s : List ℤ) : run s [] = s := rfl
@[simp] lemma run_cons (s : List ℤ) (g : G) (l : List G) :
    run s (g :: l) = run (val g s :: s) l := rfl
lemma run_append (s : List ℤ) (a b : List G) : run s (a ++ b) = run (run s a) b :=
  List.foldl_append ..

lemma run_eq (s : List ℤ) (l : List G) : ∃ r, run s l = r ++ s ∧ r.length = l.length := by
  induction l generalizing s with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons g l ih =>
    obtain ⟨r,e,n⟩ := ih (val g s :: s)
    exact ⟨r ++ [val g s],by simp [e],by simp [n]⟩

lemma run_length (s : List ℤ) (l : List G) : (run s l).length = l.length + s.length := by
  obtain ⟨r,e,n⟩ := run_eq s l
  simp [e,n]

lemma getD_shift (a s : List ℤ) (i : ℕ) : (a ++ s).getD (a.length + i) 0 = s.getD i 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

/-- Forward list of all wire values. -/
def fwd (l : List G) : List ℤ := (run [] l).reverse

lemma fwd_length (l : List G) : (fwd l).length = l.length := by simp [fwd,run_length]

lemma fwd_snoc (l : List G) (g : G) : fwd (l ++ [g]) = fwd l ++ [val g (run [] l)] := by
  simp [fwd,run_append]

lemma fwd_prefix (a b : List G) : ∃ r, fwd (a ++ b) = fwd a ++ r := by
  obtain ⟨r,e,_⟩ := run_eq (run [] a) b
  exact ⟨r.reverse,by simp [fwd,run_append,e]⟩

lemma fwd_get (l : List G) (i : ℕ) (h : i < l.length) :
    (fwd l).getD i 0 = val l[i] (run [] (l.take i)) := by
  have e : l.take i ++ [l[i]] ++ l.drop (i+1) = l := by simp
  obtain ⟨r,hr⟩ := fwd_prefix (l.take i ++ [l[i]]) (l.drop (i+1))
  rw [e] at hr
  have u : (fwd (l.take i)).length = i := by rw [fwd_length]; simp; omega
  rw [hr,fwd_snoc,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [u]),
    List.getElem?_append_right (by omega),u]
  simp

lemma run_read (l : List G) (i d : ℕ) (hi : i ≤ l.length) (h1 : 1 ≤ d) (h2 : d ≤ i) :
    rd (run [] (l.take i)) d = (fwd l).getD (i-d) 0 := by
  have hd : d ≠ 0 := by omega
  obtain ⟨r,hr⟩ := fwd_prefix (l.take i) (l.drop i)
  rw [List.take_append_drop] at hr
  have u : (fwd (l.take i)).length = i := by rw [fwd_length]; simp; omega
  have v : run [] (l.take i) = (fwd (l.take i)).reverse := by simp [fwd]
  rw [hr,rd,if_neg hd,v,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega),List.getElem?_reverse (by omega),u]
  congr 2; omega

lemma run_far (l : List G) (i d : ℕ) (hi : i ≤ l.length) (h : d = 0 ∨ i < d) :
    rd (run [] (l.take i)) d = 0 := by
  unfold rd
  split_ifs with hd
  · rfl
  rcases h with h | h
  · exact absurd h hd
  have : (run [] (l.take i)).length = i := by rw [run_length]; simp; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

/-! The SLP of a gate list. A constant zero precedes the list, and every
    reference out of range is sent to it. -/

def ref (i d : ℕ) : ℕ := if d = 0 ∨ i < d then 0 else i + 1 - d

def absGate (p : G × ℕ) : RawSLPGate :=
  let i := p.2; let g := p.1
  if g.1 = 0 then .zero else if g.1 = 1 then .one else
  if g.1 = 2 then .add (ref i g.2.1) (ref i g.2.2) else
  if g.1 = 3 then .sub (ref i g.2.1) (ref i g.2.2) else .mul (ref i g.2.1) (ref i g.2.2)

def raw (l : List G) : List RawSLPGate := .zero :: (l.zipIdx).map absGate

lemma raw_length (l : List G) : (raw l).length = l.length + 1 := by simp [raw]

lemma ref_lt (i d : ℕ) : ref i d < i + 1 := by unfold ref; split_ifs <;> omega

lemma raw_get (l : List G) (i : ℕ) (h : i < l.length) :
    (raw l)[i+1]'(by rw [raw_length]; omega) = absGate (l[i],i) := by
  simp [raw]

lemma raw_valid (l : List G) (k : ℕ) (h : k < (raw l).length) : ((raw l)[k]'h).valid k := by
  rcases k with _ | i
  · simp [raw,RawSLPGate.valid]
  rw [raw_length] at h
  rw [raw_get l i (by omega)]
  have a := ref_lt i (l[i]).2.1
  have b := ref_lt i (l[i]).2.2
  simp only [absGate]
  split_ifs
  · trivial
  · trivial
  all_goals exact ⟨a,b⟩

def builder (l : List G) : SLPBuilder :=
  ⟨(raw l).toArray,fun k h => by
    simp only [List.getElem_toArray]
    exact raw_valid l k (by simpa using h)⟩

lemma builder_size (l : List G) : (builder l).gates.size = l.length + 1 := by
  simp [builder,raw_length]

def mk (l : List G) : SLP :=
  (builder l).toSLP l.length (by rw [builder_size]; omega)

theorem mk_code (l : List G) : encodeSLP (mk l) = encList s2pEncRaw (raw l) ++ encNat l.length := by
  rw [mk,s2p_encodeSLP_toSLP]
  simp [builder]

lemma wire_eq (l : List G) : ∀ (k : ℕ) (h : k < (builder l).gates.size),
    (builder l).evalWire k h = (0 :: fwd l).getD k 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro h
    rw [SLPBuilder.evalWire]
    rcases k with _ | i
    · simp [builder,raw]
    have hi : i < l.length := by rw [builder_size] at h; omega
    have e : (builder l).gates[i+1]'h = absGate (l[i],i) := by
      simp only [builder,List.getElem_toArray]; exact raw_get l i hi
    have read (d : ℕ) (p : ref i d < (builder l).gates.size) :
        (builder l).evalWire (ref i d) p = rd (run [] (l.take i)) d := by
      rw [ih _ (ref_lt i d)]
      unfold ref
      by_cases c : d = 0 ∨ i < d
      · simp only [c,if_true,List.getD_cons_zero]
        exact (run_far l i d hi.le c).symm
      simp only [c,if_false]
      simp only [not_or,not_lt] at c
      rw [run_read l i d hi.le (by omega) c.2]
      have : i + 1 - d = (i - d) + 1 := by omega
      simp [this]
    have v : (0 :: fwd l).getD (i+1) 0 = val l[i] (run [] (l.take i)) := by
      rw [List.getD_cons_succ]; exact fwd_get l i hi
    rw [v]
    simp only [e]
    generalize l[i] = g
    obtain ⟨t,dx,dy⟩ := g
    have a := ref_lt i dx
    have b := ref_lt i dy
    rcases t with _ | _ | _ | _ | t <;>
      simp [absGate,val,a,b,read]

theorem mk_eval (l : List G) : (mk l).eval = (run [] l).headD 0 := by
  rw [mk,SLPBuilder.toSLP_eval,wire_eq]
  rcases List.eq_nil_or_concat l with e | ⟨a,g,e⟩
  · subst e; rfl
  subst e
  have t : (fwd a).length = a.length := fwd_length a
  rw [List.concat_eq_append,fwd_snoc,run_append]
  simp [List.getD_eq_getElem?_getD,t]

end Hull.Rel
#print axioms Hull.Rel.mk_eval
#print axioms Hull.Rel.mk_code
