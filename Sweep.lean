import Fan

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull
namespace Cost

def μ : Cost → Measure Plane
  | .area => volume
  | .perimeter => μH[1]

def sweep : Cost → Plane → Set Plane → Set Plane
  | .area => fan
  | .perimeter => fun _ E => E

def price : Cost → Plane → Plane → Plane → ℝ
  | .area => fun o a b => |det (a-o) (b-o)| / 2
  | .perimeter => fun _ => dist

variable (c : Cost) (o : Plane) {V H : Set Plane}

lemma nonneg (a b : Plane) : 0 ≤ c.price o a b := by
  cases c <;> simp [price,dist_nonneg]
  positivity

lemma segment_cost (a b : Plane) :
    c.μ (c.sweep o (segment ℝ a b)) = ENNReal.ofReal (c.price o a b) := by
  cases c
  · exact fan_volume o a b
  · exact (hausdorffMeasure_segment a b).trans (edist_dist _ _)

lemma measurable (a b : Plane) : MeasurableSet (c.sweep o (segment ℝ a b)) := by
  cases c
  · rw [sweep,fan_segment]
    exact ((compact_tri _ _).image (by fun_prop)).measurableSet
  · exact (isCompact_segment _ _).measurableSet

lemma null (hv : V.Finite) : c.μ (c.sweep o V) = 0 := by
  cases c
  · letI := hv.fintype
    refine measure_mono_null ?_ (measure_iUnion_null (fun i : V => seg_zero o i.val))
    rintro x ⟨y,hy,h⟩
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,h⟩
  · letI := Measure.nullSingletonClass_hausdorff Plane (by norm_num : (0 : ℝ) < 1)
    exact hv.measure_zero μH[1]

lemma union {ι : Type} (E : ι → Set Plane) :
    c.sweep o (⋃ i, E i) = ⋃ i, c.sweep o (E i) := by
  cases c
  · ext z
    simp only [sweep,fan,mem_setOf_eq,mem_iUnion]
    grind
  · rfl

lemma upper (hk : IsCompact H) :
    c.measure H ≤ c.μ (c.sweep o (frontier H)) := by
  cases c
  · exact measure_mono (fan_cover hk o)
  · exact le_rfl

lemma exact_cost (hk : IsCompact H) (hc : Convex ℝ H) (ho : o ∈ interior H) :
    c.measure H = c.μ (c.sweep o (frontier H)) := by
  refine (upper c o hk).antisymm ?_
  cases c
  · apply measure_mono
    rintro _ ⟨y,hy,h⟩
    exact hc.segment_subset (interior_subset ho) (hk.isClosed.closure_eq.subset hy.1) h
  · exact le_rfl

lemma disjoint (hv : V.Finite) (ho : o ∈ interior (convexHull ℝ V))
    (e d : Faces V) (sub : e.val ∩ d.val ⊆ V) :
    AEDisjoint c.μ (c.sweep o e.val) (c.sweep o d.val) := by
  refine measure_mono_null ?_ (null c o hv)
  cases c
  · rintro z ⟨⟨x,hx,h⟩,y,hy,g⟩
    by_cases hz : z = o
    · obtain ⟨a,ha,_⟩ := e.property.endpoints hv ⟨o,ho⟩
      subst z; exact ⟨a,ha,left_mem_segment _ _ _⟩
    have eq := same_ray ho e.property d.property hx hy hz h g
    subst y
    exact ⟨x,sub ⟨hx,hy⟩,h⟩
  · exact sub

end Cost
end Hull
