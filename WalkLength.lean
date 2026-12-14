import TraceBoundary
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Walk

variable {n : ℕ} {V : Set Plane} {u : Fin (n+1) → ℝ}
  {f : Faces V → Plane →L[ℝ] ℝ} {v : Plane} {p q : Chain n}

def piece (p q : Chain n) (i : Link n) := segment ℝ (ends p q i).1 (ends p q i).2

lemma piece_end (i : Bool) : piece p q (.inr i) = bridge p q (endIndex n i) := by cases i <;> rfl

lemma Arc.cross (a : Arc u f up p) (b : Arc u f (-up) q)
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V)
    (i j : Fin n) : edge p i ∩ edge q j ⊆ V := by
  obtain ⟨k,hk,e⟩ := a.face i
  obtain ⟨l,hl,d⟩ := b.face j
  apply (inter_subset_inter e d).trans
  apply sub
  rintro rfl
  rw [map_neg] at hl
  linarith

lemma pieces_finite (h : Strip V u) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (m : Side.Maximal V f)
    (a : Arc u f up p) (b : Arc u f (-up) q)
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V)
    (i j : Link n) (ne : i ≠ j) : (piece p q i ∩ piece p q j).Finite := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> try simp only [piece_end]
  · exact (a.touch h m (i:=i) (j:=j) (by aesop)).finite
  · exact hv.subset (a.cross b sub i j)
  · exact (a.meet m a.atPoint b.atPoint i _).finite
  · rw [inter_comm]; exact hv.subset (a.cross b sub j i)
  · exact (b.touch h m (i:=i) (j:=j) (by aesop)).finite
  · exact (b.meet m a.atPoint b.atPoint i _).finite
  · rw [inter_comm]; exact (a.meet m a.atPoint b.atPoint j _).finite
  · rw [inter_comm]; exact (b.meet m a.atPoint b.atPoint j _).finite
  exact (bridge_disjoint (i:=i) (j:=j) h hn a.atPoint b.atPoint (by aesop)).finite

lemma Arc.boundary (a : Arc u f v p) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (i : Fin n) :
    edge p i ⊆ frontier (convexHull ℝ V) := by
  obtain ⟨k,_,e⟩ := a.face i
  rw [face_union hv hn]
  exact e.trans (subset_iUnion _ k)

lemma length_le (h : Strip V u) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (m : Side.Maximal V f)
    (a : Arc u f up p) (b : Arc u f (-up) q)
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V) :
    ENNReal.ofReal (length p q) ≤ Cost.perimeter.measure (convexHull ℝ V) := by
  have inc : (⋃ i, piece p q i) ⊆ frontier (convexHull ℝ V) := by
    apply iUnion_subset
    rintro ((i|i)|i)
    · exact a.boundary hv hn i
    · exact b.boundary hv hn i
    rw [piece_end]; exact bridge_boundary h m a.atPoint b.atPoint i
  have dis : Pairwise (Function.onFun (AEDisjoint μH[1]) (piece p q)) := by
    letI := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0:ℝ) < 1)
    exact fun i j ne => (pieces_finite h hv hn m a b sub i j ne).measure_zero _
  have ms (i) : MeasurableSet (piece p q i) := (isCompact_segment _ _).measurableSet
  apply le_trans _ (measure_mono (μ:=μH[1]) inc)
  rw [measure_iUnion₀ dis (fun i => (ms i).nullMeasurableSet),tsum_fintype,length,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  exact Finset.sum_le_sum fun i _ => by rw [piece,hausdorffMeasure_segment,edist_dist,dist_eq_norm]; exact le_rfl

end Hull.Walk
#print axioms Hull.Walk.length_le
