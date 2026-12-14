import SLPBlocks
namespace Hull.Rel

/-! The residual check. Each row reads the `2C+1` designated wires; all entries
    use the same number of gates, so every distance is a closed formula. -/

variable (C B0 : ℕ)

def rowLen := (2*C+1)*(3*B0+5) + 3

def entry (ρ κ : ℕ) (m : ℤ) : List G :=
  intBlock B0 m ++ [(4,1,2 + ρ*rowLen C B0 + κ*(3*B0+5) + (3*B0+3) + (2*C+1-κ)),(2,1,3*B0+5)]

def rowBlock (ρ : ℕ) (row : List ℤ) : List G :=
  (0,0,0) :: (row.zipIdx.flatMap (fun p => entry C B0 ρ p.2 p.1) ++ [(4,1,1),(2,1,rowLen C B0)])

def sufE (Bp k : ℕ) (rows : List (List ℤ)) : List G :=
  (0,0,0) :: (rows.zipIdx.flatMap (fun p => rowBlock C B0 p.2 p.1) ++ powBlock Bp k ++
    [(4,1,5*Bp+2),(4,rows.length*rowLen C B0+5*Bp+4,rows.length*rowLen C B0+5*Bp+4),(3,2,1)])

def dotAt (S : List ℤ) (κ0 : ℕ) (row : List ℤ) : ℤ := ((row.zipIdx κ0).map (fun p => p.1 * vv C S p.2)).sum

lemma head_append {r pre : List ℤ} (h : pre ≠ []) (S : List ℤ) :
    (r ++ pre ++ S).headD 0 = (r ++ pre).headD 0 := by
  rcases r with _ | ⟨a,r⟩
  · rcases pre with _ | ⟨b,pre⟩
    · exact absurd rfl h
    rfl
  rfl

lemma entries_run (S : List ℤ) (ρ : ℕ) (row : List ℤ) (κ0 : ℕ) (pre : List ℤ)
    (hm : ∀ m ∈ row, m.natAbs < 2^B0) (hk : κ0 + row.length ≤ 2*C+1)
    (hp : pre.length = 2 + ρ*rowLen C B0 + κ0*(3*B0+5)) (hne : pre ≠ []) :
    ∃ r, run (pre ++ S) ((row.zipIdx κ0).flatMap (fun p => entry C B0 ρ p.2 p.1)) = r ++ (pre ++ S) ∧
      r.length = row.length * (3*B0+5) ∧
      (r ++ pre).headD 0 = pre.headD 0 + dotAt C S κ0 row := by
  induction row generalizing κ0 pre with
  | nil => exact ⟨[],rfl,by simp,by simp [dotAt]⟩
  | cons m row ih =>
    simp only [List.length_cons] at hk
    obtain ⟨r1,e1,l1⟩ := run_eq (pre ++ S) (intBlock B0 m)
    have h1 := intBlock_val B0 m (hm m (by simp)) (pre ++ S)
    rw [e1] at h1
    rw [intBlock_length] at l1
    have q1 : rd (r1 ++ (pre ++ S)) (2 + ρ*rowLen C B0 + κ0*(3*B0+5) + (3*B0+3) + (2*C+1-κ0)) =
        vv C S κ0 := by
      have t := rd_at (r1 ++ pre) S (2*C+1-κ0) (by omega)
      rw [List.length_append,l1,hp,List.append_assoc,show 2*C+1-κ0-1 = 2*C-κ0 by omega] at t
      rw [show 2 + ρ*rowLen C B0 + κ0*(3*B0+5) + (3*B0+3) + (2*C+1-κ0) =
        3*B0+3 + (2 + ρ*rowLen C B0 + κ0*(3*B0+5)) + (2*C+1-κ0) by ring,t,vv]
    have q2 (x : ℤ) : rd (x :: (r1 ++ (pre ++ S))) (3*B0+5) = pre.headD 0 := by
      have t := rd_at (x :: r1) (pre ++ S) 1 le_rfl
      simp only [List.length_cons,l1,List.cons_append,Nat.sub_self,getD_zero] at t
      rw [show 3*B0+5 = 3*B0+3+1+1 by ring,t]
      rcases pre with _ | ⟨b,pre⟩
      · exact absurd rfl hne
      rfl
    have v1 : val (4,1,2 + ρ*rowLen C B0 + κ0*(3*B0+5) + (3*B0+3) + (2*C+1-κ0)) (r1 ++ (pre ++ S)) =
        m * vv C S κ0 := by
      rw [val_mul,q1,rd_one,h1]
    have v2 (x : ℤ) : val (2,1,3*B0+5) (x :: (r1 ++ (pre ++ S))) = x + pre.headD 0 := by
      rw [val_add,q2,rd_cons_one]
    set prod := m * vv C S κ0
    set pre' := (prod + pre.headD 0) :: prod :: (r1 ++ pre)
    obtain ⟨r,e,l,h⟩ := ih (κ0+1) pre' (fun x hx => hm x (by simp [hx])) (by omega)
      (by simp [pre',l1,hp]; ring) (by simp [pre'])
    refine ⟨r ++ [prod + pre.headD 0,prod] ++ r1,?_,?_,?_⟩
    · rw [List.zipIdx_cons,List.flatMap_cons,entry,List.append_assoc,run_append,run_append,e1]
      simp only [run_cons,run_nil,v1,v2]
      simp only [pre',List.cons_append,List.append_assoc] at e
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      exact e
    · simp [l,l1]; ring
    · have u : (r ++ [prod + pre.headD 0,prod] ++ r1 ++ pre) = r ++ pre' := by simp [pre']
      rw [u,h]
      simp only [pre',prod,List.headD_cons,dotAt,List.zipIdx_cons,List.map_cons,List.sum_cons]
      ring

def defect (S : List ℤ) (rows : List (List ℤ)) : ℤ := (rows.map (fun row => dotAt C S 0 row ^ 2)).sum

lemma rows_run (S : List ℤ) (rows : List (List ℤ)) (ρ0 : ℕ) (pre : List ℤ)
    (hr : ∀ row ∈ rows, row.length = 2*C+1 ∧ ∀ m ∈ row, m.natAbs < 2^B0)
    (hp : pre.length = 1 + ρ0*rowLen C B0) (hne : pre ≠ []) :
    ∃ r, run (pre ++ S) ((rows.zipIdx ρ0).flatMap (fun p => rowBlock C B0 p.2 p.1)) = r ++ (pre ++ S) ∧
      r.length = rows.length * rowLen C B0 ∧
      (r ++ pre).headD 0 = pre.headD 0 + defect C S rows := by
  induction rows generalizing ρ0 pre with
  | nil => exact ⟨[],rfl,by simp,by simp [defect]⟩
  | cons row rows ih =>
    obtain ⟨len,hm⟩ := hr row (by simp)
    obtain ⟨re,ee,le,he⟩ := entries_run C B0 S ρ0 row 0 (0 :: pre) hm (by omega)
      (by simp [hp]; ring) (by simp)
    rw [len] at le
    simp only [List.cons_append] at ee
    have t1 : (re ++ 0 :: (pre ++ S)).headD 0 = dotAt C S 0 row := by
      have u := head_append (r := re) (pre := 0 :: pre) (by simp) S
      simp only [List.append_assoc,List.cons_append] at u
      rw [u,he]; simp
    have t2 (x : ℤ) : rd (x :: (re ++ 0 :: (pre ++ S))) (rowLen C B0) = pre.headD 0 := by
      have u := rd_at' (x :: re ++ [0]) (pre ++ S) (rowLen C B0) 1 le_rfl
        (by simp [le,rowLen])
      simp only [List.cons_append,List.append_assoc,List.nil_append,Nat.sub_self,
        getD_zero] at u
      rw [u]
      rcases pre with _ | ⟨b,pre⟩
      · exact absurd rfl hne
      rfl
    set d := dotAt C S 0 row
    set pre' := (d*d + pre.headD 0) :: (d*d) :: (re ++ 0 :: pre)
    obtain ⟨r,e,l,h⟩ := ih (ρ0+1) pre' (fun x hx => hr x (by simp [hx]))
      (by simp [pre',le,hp,rowLen]; ring) (by simp [pre'])
    refine ⟨r ++ [d*d + pre.headD 0,d*d] ++ re ++ [0],?_,?_,?_⟩
    · rw [List.zipIdx_cons,List.flatMap_cons,rowBlock,run_append]
      simp only [run_cons,val_zero]
      rw [run_append,ee]
      simp only [run_cons,run_nil,val_mul,val_add,rd_one,t1,t2]
      simp only [pre',List.cons_append,List.append_assoc] at e
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      exact e
    · simp [l,le,rowLen]; ring
    · have u : (r ++ [d*d + pre.headD 0,d*d] ++ re ++ [0] ++ pre) = r ++ pre' := by simp [pre']
      rw [u,h]
      simp only [pre',d,List.headD_cons,defect,List.map_cons,List.sum_cons]
      ring

lemma sufE_val (S : List ℤ) (Bp k : ℕ) (rows : List (List ℤ))
    (hr : ∀ row ∈ rows, row.length = 2*C+1 ∧ ∀ m ∈ row, m.natAbs < 2^B0) :
    (run S (sufE C B0 Bp k rows)).headD 0 = 2^(k % 2^Bp) * defect C S rows - S.getD 0 0 ^ 2 := by
  obtain ⟨r,e,l,h⟩ := rows_run C B0 S rows 0 [0] hr (by simp) (by simp)
  simp only [List.singleton_append] at e h
  obtain ⟨r2,e2,l2⟩ := run_eq (r ++ 0 :: S) (powBlock Bp k)
  have h2 := powBlock_val Bp k (r ++ 0 :: S)
  rw [e2] at h2
  rw [powBlock_length] at l2
  have a1 : rd (r2 ++ (r ++ 0 :: S)) (5*Bp+2) = defect C S rows := by
    rw [show 5*Bp+2 = r2.length + 1 by omega,rd_at _ _ _ le_rfl,Nat.sub_self,getD_zero]
    have u := head_append (r := r) (pre := [0]) (by simp) S
    simp only [List.append_assoc,List.singleton_append] at u
    rw [u,h]; simp
  have a2 (x : ℤ) : rd (x :: (r2 ++ (r ++ 0 :: S))) (rows.length*rowLen C B0+5*Bp+4) = S.getD 0 0 := by
    have u := rd_at' (x :: r2 ++ r ++ [0]) S (rows.length*rowLen C B0+5*Bp+4) 1 le_rfl
      (by simp [l2,l]; omega)
    simpa using u
  simp only [sufE,run_cons,val_zero,run_append,e,e2,run_nil]
  simp only [List.headD_cons,val_mul,val_sub,rd_one,h2,a1,rd_cons_succ,a2,zero_add]
  ring

end Hull.Rel
#print axioms Hull.Rel.sufE_val
