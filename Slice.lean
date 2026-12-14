import Walk
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

abbrev X : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

lemma up_ne : up ≠ 0 := by
  intro h
  have a := congrArg (fun x : Plane => x 1) h
  simp [up] at a

lemma kernel_up : Side.Kernel X up := by
  intro x h
  refine ⟨x 1,?_⟩
  simpa using vertical (x:=0) (y:=x) h.symm

lemma kernel_down : Side.Kernel X (-up) := by
  intro x hx
  obtain ⟨t,rfl⟩ := kernel_up x hx
  exact ⟨-t,by simp⟩

variable {V : Set Plane} {f : Faces V → Plane →L[ℝ] ℝ} {v x y : Plane}

def OnSide (f : Faces V → Plane →L[ℝ] ℝ) (v x : Plane) :=
  ∃ i : Faces V, 0 < f i v ∧ x ∈ i.val

lemma OnSide.mem (hx : OnSide f v x) (h : Side.Maximal V f) : x ∈ convexHull ℝ V := by
  obtain ⟨i,_,hi⟩ := hx
  exact (h i x hi).1

lemma OnSide.unique (hx : OnSide f v x) (hy : OnSide f v y) (h : Side.Maximal V f)
    (ker : Side.Kernel X v) (e : X x = X y) : x = y := by
  obtain ⟨i,a,b⟩ := hx
  obtain ⟨j,c,d⟩ := hy
  exact Side.same h ker a c b d e

lemma bracket (h : Side.Maximal V f) {z : Plane} (hz : z ∈ V)
    (a : OnSide f up x) (b : OnSide f (-up) y) (e : X x = X z) (d : X y = X z) :
    Below y z ∧ Below z x := by
  obtain ⟨i,hi,u⟩ := a
  obtain ⟨j,hj,w⟩ := b
  have hz' := subset_convexHull ℝ V hz
  have le := (h i x u).2.1 z hz'
  have ge := (h j y w).2.1 z hz'
  rw [vertical e,map_add,map_smul,smul_eq_mul] at le
  rw [vertical d,map_add,map_smul,smul_eq_mul] at ge
  rw [map_neg] at hj
  exact ⟨⟨d,by nlinarith⟩,⟨e.symm,by nlinarith⟩⟩

lemma project_seg (a b : Plane) : X '' segment ℝ a b = uIcc (X a) (X b) := by
  rw [← segment_eq_uIcc]
  exact image_segment ℝ X.toLinearMap.toAffineMap a b

variable [Fintype (Faces V)] {p q : Faces V → Plane}

lemma slice (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (h : Side.Maximal V f) (ne : v ≠ 0) (ker : X v = 0)
    (a : x ∈ convexHull ℝ V) (b : y ∈ convexHull ℝ V) {t : ℝ} (ht : t ∈ Icc (X x) (X y)) :
    ∃ z, OnSide f v z ∧ X z = t := by
  have m := side_cover (f:=f) hv hn ends (fun i u hu w hw => (h i w hw).2.2 u hu) b a ne ker ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  split at hi
  next pos =>
    obtain ⟨z,hz,e⟩ := hi
    exact ⟨z,⟨i,pos,hz⟩,e⟩
  exact hi.elim

/-- Between consecutive input abscissae, the face through the midpoint spans the interval. -/
lemma join (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, p i ∈ V ∧ q i ∈ V ∧ i.val = segment ℝ (p i) (q i))
    (h : Side.Maximal V f) (ne : v ≠ 0) (zero : X v = 0) (ker : Side.Kernel X v)
    (hx : OnSide f v x) (hy : OnSide f v y) (le : X x ≤ X y)
    (gap : ∀ z ∈ V, X z ≤ X x ∨ X y ≤ X z) :
    ∃ i : Faces V, 0 < f i v ∧ segment ℝ x y ⊆ i.val := by
  rcases le.eq_or_lt with eq|lt
  · obtain rfl := hx.unique hy h ker eq
    obtain ⟨i,hi,u⟩ := hx
    exact ⟨i,hi,by simpa⟩
  obtain ⟨z,⟨i,hi,hz⟩,ez⟩ := slice hv hn (fun i => (ends i).2.2) h ne zero
    (hx.mem h) (hy.mem h) (t:=(X x+X y)/2) ⟨by linarith,by linarith⟩
  obtain ⟨a,b,e⟩ := ends i
  have pr : X '' i.val = uIcc (X (p i)) (X (q i)) := by rw [e,project_seg]
  have mid : X z ∈ X '' i.val := mem_image_of_mem _ hz
  rw [pr,mem_uIcc,ez] at mid
  have inc : Icc (X x) (X y) ⊆ X '' i.val := by
    rw [pr]
    intro t ht
    rw [mem_uIcc]
    obtain ⟨u,w⟩ := ht
    rcases mid with ⟨l,r⟩|⟨l,r⟩
    · left
      constructor
      · exact (Or.resolve_right (gap _ a) (by linarith)).trans u
      exact w.trans (Or.resolve_left (gap _ b) (by linarith))
    right
    constructor
    · exact (Or.resolve_right (gap _ b) (by linarith)).trans u
    exact w.trans (Or.resolve_left (gap _ a) (by linarith))
  have on {w : Plane} (hw : OnSide f v w) (m : X w ∈ Icc (X x) (X y)) : w ∈ i.val := by
    obtain ⟨u,hu,d⟩ := inc m
    exact hw.unique ⟨i,hi,hu⟩ h ker d.symm ▸ hu
  have c : Convex ℝ i.val := by rw [e]; exact convex_segment _ _
  exact ⟨i,hi,c.segment_subset (on hx ⟨le_rfl,le⟩) (on hy ⟨le,le_rfl⟩)⟩

end Hull.Walk
#print axioms Hull.Walk.join
