import SideMeasure
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Side

variable {V : Set Plane} {p q : Faces V → Plane}

lemma maximal_exists (V : Set Plane) : ∃ f, Maximal V f := by
  choose f r b c e _ using fun i : Faces V => i.property
  refine ⟨f,fun i x hx => ?_⟩
  have h := (e i).subset hx
  have eq : f i x = r i := h.2
  rw [eq]
  have le : convexHull ℝ V ⊆ (f i) ⁻¹' Iic (r i) :=
    convexHull_min (b i) (convex_halfSpace_le (f i).isLinear _)
  exact ⟨h.1,le,c i⟩

lemma width_upper [Fintype (Faces V)] (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty)
    (ends : ∀ i : Faces V, i.val = segment ℝ (p i) (q i))
    (sub : ∀ i j : Faces V, i ≠ j → i.val ∩ j.val ⊆ V)
    {l : Plane →L[ℝ] ℝ} {v : Plane} (ker : Kernel l v) {a b : ℝ} (ab : a ≤ b)
    (bd : ∀ x ∈ convexHull ℝ V, l x ∈ Icc a b) :
    (∑ i, |l (p i-q i)|) ≤ 2*(b-a) := by
  obtain ⟨f,h⟩ := maximal_exists V
  have k : Kernel l (-v) := by
    intro x hx
    obtain ⟨t,rfl⟩ := ker x hx
    exact ⟨-t,by simp⟩
  rw [two_mul]
  apply le_trans _ (add_le_add (upper hv ends sub h ker ab bd) (upper hv ends sub h k ab bd))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [map_sub,map_neg]
  rcases lt_trichotomy (f i v) 0 with hi|hi|hi
  · simp [hi,hi.not_gt]
  · have e := flat hn h ker hi (a:=p i) (b:=q i)
      (by rw [ends]; exact left_mem_segment _ _ _) (by rw [ends]; exact right_mem_segment _ _ _)
    simp [hi,e]
  simp [hi,hi.not_gt]

lemma view_kernel (t : ℝ) : Kernel (view t) (direction t) := by
  intro x hx
  exact exists_smul_eq_of_det_eq_zero (direction_ne t) (neg_eq_zero.mp hx)

theorem majorant {ι : Type} [Fintype ι] (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (w : ι → Plane)
    (bound : ∀ l : Plane →L[ℝ] ℝ, ∀ x ∈ V, ∀ y ∈ V, 2*(l x-l y) ≤ ∑ i, |l (w i)|) :
    Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal (∑ i, ‖w i‖) := by
  obtain ⟨inst,p,q,_,ends,sub⟩ := enumerate_faces hv hn
  have ed (i : Faces V) := (ends i).2.2
  rw [perimeter_faces hv hn ed sub]
  apply ENNReal.ofReal_le_ofReal
  apply compare_vectors
  intro t
  let l := view t
  have ne : V.Nonempty := by
    by_contra! h
    simp [h] at hn
  obtain ⟨x,hx,mx⟩ := hv.isCompact.exists_isMaxOn ne l.continuous.continuousOn
  obtain ⟨y,hy,mn⟩ := hv.isCompact.exists_isMinOn ne l.continuous.continuousOn
  apply le_trans _ (bound l x hx y hy)
  apply width_upper hv hn ed sub (view_kernel t) (mn hx)
  have a : convexHull ℝ V ⊆ l ⁻¹' Ici (l y) :=
    convexHull_min (fun _ hz => mn hz) (convex_halfSpace_ge l.isLinear _)
  have b : convexHull ℝ V ⊆ l ⁻¹' Iic (l x) :=
    convexHull_min (fun _ hz => mx hz) (convex_halfSpace_le l.isLinear _)
  exact fun _ hz => ⟨a hz,b hz⟩

end Hull.Side
#print axioms Hull.Side.majorant
