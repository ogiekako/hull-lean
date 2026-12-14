import WalkLength
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

variable {n : ℕ} {V : Set Plane}

lemma sort (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (size : V.ncard ≤ n+1) : ∃ u : Fin (n+1) → ℝ, Strip V u := by
  classical
  have ne : V.Nonempty := by
    by_contra! h
    simp [h] at hn
  let s := (hv.image X).toFinset
  have eq : (s : Set ℝ) = X '' V := (hv.image X).coe_toFinset
  have pos : 0 < s.card := Finset.card_pos.mpr (by simpa [← Finset.coe_nonempty,eq] using ne.image X)
  have b : s.card ≤ n+1 := by
    rw [← ncard_coe_finset,eq]
    exact (ncard_image_le hv).trans size
  let t : Fin (n+1) → Fin s.card := fun i => ⟨min i.val (s.card-1),by omega⟩
  have sur : Function.Surjective t := by
    intro j
    exact ⟨⟨j.val,by omega⟩,Fin.ext (min_eq_left (by change j.val ≤ s.card-1; omega))⟩
  have mon : Monotone t := fun _ _ h => Fin.mk_le_mk.mpr (min_le_min_right _ h)
  refine ⟨s.orderEmbOfFin rfl ∘ t,(s.orderEmbOfFin rfl).monotone.comp mon,?_⟩
  rw [range_comp,sur.range_eq,image_univ,Finset.range_orderEmbOfFin,eq]

theorem exact_length (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (size : V.ncard ≤ n+1) :
    ∃ p q : Chain n, Encloses V p q ∧
      Cost.perimeter.measure (convexHull ℝ V) = ENNReal.ofReal (length p q) := by
  obtain ⟨u,h⟩ := sort hv hn size
  obtain ⟨inst,a,b,_,e,sub⟩ := enumerate_faces hv hn
  obtain ⟨f,m⟩ := Side.maximal_exists V
  have ends (i : Faces V) := (e i).2.2
  have z : X up = 0 := rfl
  have d : X (-up) = 0 := by rw [map_neg,z,neg_zero]
  obtain ⟨p,hp⟩ := h.chain hv hn m ends up_ne z
  obtain ⟨q,hq⟩ := h.chain hv hn m ends (neg_ne_zero.mpr up_ne) d
  have l : Arc u f up p :=
    ⟨hp,kernel_up,h.edge_face hv hn m e up_ne z kernel_up hp⟩
  have r : Arc u f (-up) q :=
    ⟨hq,kernel_down,h.edge_face hv hn m e (neg_ne_zero.mpr up_ne) d kernel_down hq⟩
  have inc := h.encloses m hp hq
  exact ⟨p,q,inc,(sound hv hn inc).antisymm (length_le h hv hn m l r sub)⟩

theorem walk_iff (hv : V.Finite) (hn : (interior (convexHull ℝ V)).Nonempty)
    (size : V.ncard ≤ n+1) {L : ℝ} (pos : 0 ≤ L) :
    Cost.perimeter.measure (convexHull ℝ V) ≤ ENNReal.ofReal L ↔
      ∃ p q : Chain n, Encloses V p q ∧ length p q ≤ L := by
  constructor
  · intro le
    obtain ⟨p,q,h,e⟩ := exact_length hv hn size
    exact ⟨p,q,h,(ENNReal.ofReal_le_ofReal_iff pos).mp (e.symm.trans_le le)⟩
  rintro ⟨p,q,h,t⟩
  exact (sound hv hn h).trans (ENNReal.ofReal_le_ofReal t)

/-- One more position than the number of input vertices permits repeated abscissae. -/
theorem perimeter_witness {f : Family} (r : Motion) (x : Input f) :
    Yes r .perimeter x ↔ 0 ≤ x.budget ∧ ∃ m : Moves x.data, (∀ i, r.allows (m i)) ∧
      Separated (normalizeConn x.data) (rigidMotionsToPlacement (scaled x.data m)) ∧
      ∃ p q : Chain (Fintype.card (Index x.data)),
        (∀ j, ∃ i, Below (q i) (points x.data m j) ∧ Below (points x.data m j) (p i)) ∧
        length p q ≤ x.budget := by
  classical
  rw [witness]
  refine and_congr_right fun hb => exists_congr fun m =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  let v := points x.data m
  have hn : (interior (convexHull ℝ (range v))).Nonempty := by
    rw [points_range,← body_vertices]
    exact contains_interior _ _ (subset_convexHull ℝ _)
  have size : (range v).ncard ≤ Fintype.card (Index x.data)+1 := by
    letI := (finite_range v).fintype
    exact le_trans (by simpa using Fintype.card_range_le v) (Nat.le_succ _)
  rw [← points_range,walk_iff (finite_range v) hn size (by exact_mod_cast hb)]
  simp only [Encloses,forall_mem_range,v]

end Hull.Walk
#print axioms Hull.Walk.perimeter_witness
