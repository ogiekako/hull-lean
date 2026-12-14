import SLPRel
namespace Hull.Rel

@[simp] lemma rd_cons_one (a : ℤ) (s : List ℤ) : rd (a :: s) 1 = a := rfl
@[simp] lemma rd_cons_succ (a : ℤ) (s : List ℤ) (d : ℕ) : rd (a :: s) (d+2) = rd s (d+1) := by
  simp [rd]

lemma val_zero (a b : ℕ) (s : List ℤ) : val (0,a,b) s = 0 := rfl
lemma val_one (a b : ℕ) (s : List ℤ) : val (1,a,b) s = 1 := rfl
lemma val_add (a b : ℕ) (s : List ℤ) : val (2,a,b) s = rd s a + rd s b := rfl
lemma val_sub (a b : ℕ) (s : List ℤ) : val (3,a,b) s = rd s a - rd s b := rfl
lemma val_mul (a b : ℕ) (s : List ℤ) : val (4,a,b) s = rd s a * rd s b := rfl

lemma rd_one (s : List ℤ) : rd s 1 = s.headD 0 := by cases s <;> rfl

lemma rd_at (pre st : List ℤ) (e : ℕ) (he : 1 ≤ e) :
    rd (pre ++ st) (pre.length + e) = st.getD (e-1) 0 := by
  rw [rd,if_neg (by omega),show pre.length + e - 1 = pre.length + (e-1) by omega,getD_shift]

lemma rd_at' (pre st : List ℤ) (d e : ℕ) (he : 1 ≤ e) (hd : d = pre.length + e) :
    rd (pre ++ st) d = st.getD (e-1) 0 := by rw [hd]; exact rd_at pre st e he

lemma getD_zero (s : List ℤ) : s.getD 0 0 = s.headD 0 := by cases s <;> rfl

lemma head_run (s : List ℤ) (l : List G) (h : l ≠ []) (r : List ℤ) (e : run s l = r ++ s)
    (n : r.length = l.length) : (r ++ s).headD 0 = r.headD 0 := by
  rcases r with _ | ⟨a,r⟩
  · simp at n; exact absurd (List.length_eq_zero_iff.mp n.symm) h
  rfl

/-! Integer constants from their binary digits. -/

def bitGates (b : Bool) : List G := [(2,1,1),(if b then 1 else 0,0,0),(2,2,1)]

def natBlock (B n : ℕ) : List G :=
  (0,0,0) :: (List.range B).flatMap (fun t => bitGates (n.testBit (B-1-t)))

lemma natBlock_length (B n : ℕ) : (natBlock B n).length = 3*B+1 := by
  simp [natBlock,bitGates,List.length_flatMap]; ring

lemma natBlock_succ (B n : ℕ) : natBlock (B+1) n = natBlock B (n/2) ++ bitGates (n.testBit 0) := by
  unfold natBlock
  rw [List.range_succ,List.flatMap_append]
  simp only [List.cons_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Nat.add_sub_cancel,Nat.sub_self]
  congr 2
  apply List.flatMap_congr
  intro t ht
  rw [List.mem_range] at ht
  rw [show B - t = (B - 1 - t) + 1 by omega,Nat.testBit_succ]

lemma natBlock_val (B n : ℕ) (s : List ℤ) :
    (run s (natBlock B n)).headD 0 = ((n % 2^B : ℕ) : ℤ) := by
  induction B generalizing n s with
  | zero => simp [natBlock,val]
  | succ B ih =>
    rw [natBlock_succ,run_append]
    have h := ih (n/2) s
    generalize run s (natBlock B (n/2)) = st at h
    rw [List.headD_eq_head?_getD] at h
    have e : n % 2^(B+1) = n % 2 + 2 * (n/2 % 2^B) := by rw [pow_succ',Nat.mod_mul]
    rw [e,Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with c | c <;>
      simp [bitGates,val,rd_one,h,c] <;> ring

def intBlock (B : ℕ) (z : ℤ) : List G :=
  natBlock B z.natAbs ++ [(0,0,0),(if z < 0 then 3 else 2,1,2)]

lemma intBlock_length (B : ℕ) (z : ℤ) : (intBlock B z).length = 3*B+3 := by
  simp [intBlock,natBlock_length]

lemma intBlock_val (B : ℕ) (z : ℤ) (h : z.natAbs < 2^B) (s : List ℤ) :
    (run s (intBlock B z)).headD 0 = z := by
  rw [intBlock,run_append]
  have t := natBlock_val B z.natAbs s
  rw [Nat.mod_eq_of_lt h,Int.natCast_natAbs] at t
  generalize run s (natBlock B z.natAbs) = st at t
  rw [List.headD_eq_head?_getD] at t
  by_cases c : z < 0
  · simp [val,rd_one,t,c,abs_of_neg c]
  · simp [val,rd_one,t,c,abs_of_nonneg (not_lt.mp c)]

/-! Powers of two by repeated squaring. -/

def powGates (b : Bool) : List G := [(4,1,1),(1,0,0),(if b then 1 else 0,0,0),(2,1,2),(4,1,4)]

def powBlock (B k : ℕ) : List G :=
  (1,0,0) :: (List.range B).flatMap (fun t => powGates (k.testBit (B-1-t)))

lemma powBlock_length (B k : ℕ) : (powBlock B k).length = 5*B+1 := by
  simp [powBlock,powGates,List.length_flatMap]; ring

lemma powBlock_succ (B k : ℕ) : powBlock (B+1) k = powBlock B (k/2) ++ powGates (k.testBit 0) := by
  unfold powBlock
  rw [List.range_succ,List.flatMap_append]
  simp only [List.cons_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Nat.add_sub_cancel,Nat.sub_self]
  congr 2
  apply List.flatMap_congr
  intro t ht
  rw [List.mem_range] at ht
  rw [show B - t = (B - 1 - t) + 1 by omega,Nat.testBit_succ]

lemma powBlock_val (B k : ℕ) (s : List ℤ) :
    (run s (powBlock B k)).headD 0 = 2^(k % 2^B) := by
  induction B generalizing k s with
  | zero => simp [powBlock,val,Nat.mod_one]
  | succ B ih =>
    rw [powBlock_succ,run_append]
    have h := ih (k/2) s
    generalize run s (powBlock B (k/2)) = st at h
    rw [List.headD_eq_head?_getD] at h
    have e : k % 2^(B+1) = k % 2 + 2 * (k/2 % 2^B) := by rw [pow_succ',Nat.mod_mul]
    rw [e,Nat.testBit_zero,pow_add,two_mul,pow_add]
    rcases Nat.mod_two_eq_zero_or_one k with c | c <;>
      simp [powGates,val,rd_one,h,c]

/-! The checks on the designated wires. The last wire of the witness is the
    denominator `d`, and the `κ`-th entry of the vector is `2C-κ` wires back. -/

variable (C : ℕ)

def vv (S : List ℤ) (κ : ℕ) : ℤ := S.getD (2*C-κ) 0
def lv (S : List ℤ) (j : ℕ) : ℤ := S.getD (3*C-j) 0

def sufL (j : ℕ) : List G := [(0,0,0),(3,1,3*C+2-j)]

lemma sufL_val (S : List ℤ) {j : ℕ} (hj : j < C) : (run S (sufL C j)).headD 0 = - lv C S j := by
  have r := rd_at [0] S (3*C+1-j) (by omega)
  simp only [List.length_singleton,List.singleton_append] at r
  rw [show 1 + (3*C+1-j) = 3*C+2-j by omega,show 3*C+1-j-1 = 3*C-j by omega] at r
  simp [sufL,val,r,lv]

def sufN (j : ℕ) : List G :=
  [(4,2*C+1-2*j,2*C+1-2*j),(4,2*C+1-2*j,2*C+1-2*j),(2,2,1),(4,3*C+4-j,3*C+4-j),(3,2,1)]

lemma sufN_val (S : List ℤ) {j : ℕ} (hj : j < C) : (run S (sufN C j)).headD 0 =
    vv C S (2*j) ^ 2 + vv C S (2*j+1) ^ 2 - lv C S j ^ 2 := by
  have x := rd_at [] S (2*C+1-2*j) (by omega)
  have y (a : ℤ) := rd_at [a] S (2*C-2*j) (by omega)
  have z (a b c : ℤ) := rd_at [a,b,c] S (3*C+1-j) (by omega)
  simp only [List.length_nil,List.length_cons,List.nil_append,
    List.cons_append,zero_add] at x y z
  rw [show 1 + (2*C-2*j) = 2*C+1-2*j by omega] at y
  rw [show 2 + 1 + (3*C+1-j) = 3*C+4-j by omega] at z
  simp only [sufN,run_cons,run_nil,List.headD_cons,val]
  simp [x,y,z,vv,lv,show 2*C+1-2*j-1 = 2*C-2*j by omega,show 2*C-2*j-1 = 2*C-(2*j+1) by omega,
    show 3*C+1-j-1 = 3*C-j by omega]
  ring

def accGates : List G := (0,0,0) :: List.replicate C (2,1,3*C+2)

lemma acc_run (S : List ℤ) (n : ℕ) (hn : n ≤ C) : ∃ r, run S ((0,0,0) :: List.replicate n (2,1,3*C+2)) =
    r ++ S ∧ r.length = n+1 ∧ r.headD 0 = ((List.range n).map (lv C S)).sum := by
  induction n with
  | zero => exact ⟨[0],rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨r,e,l,h⟩ := ih (by omega)
    rw [List.replicate_succ',← List.cons_append,run_append,e]
    refine ⟨_ :: r,rfl,by simp [l],?_⟩
    have t := rd_at r S (3*C+2-n-1) (by omega)
    rw [l,show n + 1 + (3*C+2-n-1) = 3*C+2 by omega,show 3*C+2-n-1-1 = 3*C-n by omega] at t
    simp only [List.headD_cons,val]
    simp [t,rd_one,List.sum_range_succ,lv]
    rcases r with _ | ⟨a,r⟩
    · simp at l
    simpa using h

def sufB (Bp k B0 : ℕ) (cap : ℤ) : List G :=
  accGates C ++ powBlock Bp k ++ [(4,1,5*Bp+2)] ++ intBlock B0 cap ++
    [(4,1,3*B0+5),(1,0,0),(2,1,2),(4,1,C+5*Bp+3*B0+10),(3,3*B0+8,1)]

lemma sufB_val (S : List ℤ) (Bp k B0 : ℕ) {cap : ℤ} (hc : cap.natAbs < 2^B0) :
    (run S (sufB C Bp k B0 cap)).headD 0 =
      2^(k % 2^Bp) * ((List.range C).map (lv C S)).sum -
        (cap * 2^(k % 2^Bp) + 1) * S.getD 0 0 := by
  obtain ⟨r1,e1,l1,h1⟩ := acc_run C S C le_rfl
  obtain ⟨r2,e2,l2⟩ := run_eq (r1 ++ S) (powBlock Bp k)
  have h2 := powBlock_val Bp k (r1 ++ S)
  rw [e2] at h2
  rw [powBlock_length] at l2
  set w : ℤ := 2^(k % 2^Bp)
  set A := ((List.range C).map (lv C S)).sum
  have a1 : rd (r2 ++ (r1 ++ S)) (5*Bp+2) = A := by
    rw [show 5*Bp+2 = r2.length + 1 by omega,rd_at _ _ _ le_rfl,getD_zero,← h1]
    rcases r1 with _ | ⟨b,r1⟩
    · simp at l1
    rfl
  have a2 : rd (r2 ++ (r1 ++ S)) 1 = w := by rw [rd_one,h2]
  set st := (w * A) :: (r2 ++ (r1 ++ S))
  obtain ⟨r4,e4,l4⟩ := run_eq st (intBlock B0 cap)
  have h4 := intBlock_val B0 cap hc st
  rw [e4] at h4
  rw [intBlock_length] at l4
  have a3 : rd (r4 ++ st) (3*B0+5) = w := by
    rw [show 3*B0+5 = r4.length + 2 by omega,rd_at _ _ _ (by omega)]
    rcases r2 with _ | ⟨b,r2⟩
    · simp at l2
    simp [st,← h2]
  have a4 : rd (r4 ++ st) 1 = cap := by rw [rd_one,h4]
  have a5 (x y z : ℤ) : rd (x :: y :: z :: (r4 ++ st)) (C+5*Bp+3*B0+10) = S.getD 0 0 := by
    have t := rd_at ([x,y,z] ++ r4 ++ [w*A] ++ r2 ++ r1) S 1 le_rfl
    simp only [List.length_append,List.length_cons,l1,l2,l4,
      List.append_assoc,List.cons_append,List.nil_append] at t
    convert t using 2
    all_goals first | rfl | omega
  have a6 (x y z u : ℤ) : rd (x :: y :: z :: u :: (r4 ++ st)) (3*B0+8) = w * A := by
    have t := rd_at ([x,y,z,u] ++ r4) st 1 le_rfl
    simp only [List.length_cons,l4,List.cons_append,List.nil_append] at t
    convert t using 2
    rfl
  simp only [sufB,accGates,run_append,e1,e2,run_cons,run_nil]
  have v1 : val (4,1,5*Bp+2) (r2 ++ (r1 ++ S)) = w * A := by simp [val,a1,a2]
  rw [v1,e4]
  simp only [List.headD_cons]
  have v2 : val (4,1,3*B0+5) (r4 ++ st) = cap * w := by simp [val,a3,a4]
  have v3 (s : List ℤ) : val (1,0,0) s = 1 := by simp [val]
  have v4 (a : ℤ) (s : List ℤ) : val (2,1,2) (1 :: a :: s) = 1 + a := by simp [val]
  have v5 (a b c : ℤ) : val (4,1,C+5*Bp+3*B0+10) (a :: b :: c :: (r4 ++ st)) =
      a * S.getD 0 0 := by simp [val,a5]
  have v6 (a b c d : ℤ) : val (3,3*B0+8,1) (a :: b :: c :: d :: (r4 ++ st)) = w * A - a := by
    simp [val,a6]
  rw [v2,v3,v4,v5,v6]
  ring

end Hull.Rel
#print axioms Hull.Rel.sufB_val
