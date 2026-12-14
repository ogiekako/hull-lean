import AffineSpan
open Set
noncomputable section
namespace Hull.Tensor

def auxBlock (t : ℝ) (h : Small t) : Block where
  D := Fin 2
  R := Fin 3
  dims := by simp
  y := ![(aux t).re-1,(aux t).im]
  u := fun i => G t (pick i)
  c := fun i => ![U (pick i) 2,U (pick i) 3]
  bounded := by intro i a; fin_cases a <;> exact (U_grid _ _).mono (by decide)
  unit := fun _ => G_unit _ _
  ball := by
    have eq : (fun i => normal ![U (pick i) 2,U (pick i) 3] (G t (pick i))) = tilt t := by
      funext i
      apply PiLp.ext
      intro a
      fin_cases a <;> rfl
    rw [eq]
    exact aux_span h

def mixBlock (t s : ℝ) (ht : Small t) (hs : Small s) : Block where
  D := I × I
  R := Index
  dims := by simp [Index,I]
  y := fun ab => X t ab.1 * X s ab.2
  u := form (X t) (X s) (fun ab => X t ab.1 * X s ab.2)
  c := coeff
  bounded := coeff_grid
  unit := (product ht hs).1
  ball := (product ht hs).2.2

variable {V : Span} {k : ℕ} {t s : ℝ}

lemma aux_ready (ht : Small t) (x : Known V k (z t)) :
    (auxBlock t ht).ready V (k+8) := by
  intro i
  let j := pick i
  have eq : (auxBlock t ht).offset i =
      1+U j 0*((z t).re-1:ℝ)+U j 1*(z t).im := by
    change G t j - (∑ a : Fin 2, ![U j 2,U j 3] a * (↑(![(aux t).re-1,(aux t).im] a) : ℂ)) = _
    simp [G,row,Fin.sum_univ_succ,X]; ring
  rw [eq]
  have a : Aff V (k+1) ((z t).re-1) := x.1.add (Aff.fixed (Grid.one k)).neg
  have b := Known.term (U_grid j 0) a
  have c := Known.term (U_grid j 1) x.2
  exact (((Known.one V _).add b).add (c.pad (by omega))).pad (by omega)

lemma known_row (x : Known V k (z t)) (y : Known V k (aux t)) (i : I) :
    Known V (1+(k+1)+4) (row i (X t)) := by
  rw [show (4:ℕ) = Fintype.card I by simp [I],row]
  apply Known.total (k := 1+(k+1))
  intro a
  apply Known.term (k := k+1) (U_grid _ _)
  fin_cases a
  · exact x.1.add (Aff.fixed (Grid.one k)).neg
  · exact x.2.pad (by omega)
  · exact y.1.add (Aff.fixed (Grid.one k)).neg
  · exact y.2.pad (by omega)

lemma mix_ready (ht : Small t) (hs : Small s)
    (x : Known V k (z t)) (y : Known V k (aux t)) (v : Known V k (z s)) (w : Known V k (aux s)) :
    (mixBlock t s ht hs).ready V (k+8) := by
  rintro ⟨i,j,b⟩
  simp only [Block.offset,mixBlock,form]
  erw [add_sub_cancel_right]
  exact (((Known.one V _).add (known_row x y i)).add
    (((known_row v w j).twisted b).pad (by omega))).pad (by omega)

def grow (V : Span) (b : Block) : Span := V ∪ range b.y

lemma old (V : Span) (b : Block) : V ≤ grow V b := subset_union_left
lemma fresh (V : Span) (b : Block) (a : b.D) : Aff (grow V b) 0 (b.y a) :=
  .atom (Or.inr (mem_range_self _))

lemma Block.value {b : Block} (h : b.ready V k) (i : b.R) :
    Known (grow V b) (k+20) (b.u i) := by
  have t := (h i).mono (old V b)
  have r : Known (grow V b) (3+0+Fintype.card b.D) (∑ a, b.c i a * b.y a) :=
    Known.total fun a => Known.term (b.bounded _ _) (fresh V b a)
  have := b.dims.1
  simpa only [offset,sub_add_cancel] using
    (t.pad (by omega : k ≤ k+19)).add (r.pad (by omega))

lemma aux_value (V : Span) (ht : Small t) :
    Known (grow V (auxBlock t ht)) 1 (aux t) := by
  let b := auxBlock t ht
  have r : Aff (grow V b) 0 ((aux t).re-1) := fresh V b (0 : Fin 2)
  exact ⟨by simpa using r.add (.fixed (Grid.one 0)),(fresh V b (1 : Fin 2)).pad (by decide)⟩

end Hull.Tensor
#print axioms Hull.Tensor.aux_ready
#print axioms Hull.Tensor.mix_ready
