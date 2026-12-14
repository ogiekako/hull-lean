import Triangle
import Support

open ConnLean Schoenflies Schoenflies.Plane Set MeasureTheory
noncomputable section
namespace Hull
variable {V H : Set Plane} {o x y : Plane}

def fan (o : Plane) (E : Set Plane) := {z | ∃ x ∈ E, z ∈ segment ℝ o x}

lemma fan_mono {S T : Set Plane} (h : S ⊆ T) : fan o S ⊆ fan o T :=
  fun _ ⟨x,hx,he⟩ => ⟨x,h hx,he⟩

lemma fan_cover (hk : IsCompact H) (o : Plane) :
    H ⊆ fan o (frontier H) := by
  intro x hx
  obtain ⟨v,hv,hxv⟩ : ∃ v : Plane, v ≠ 0 ∧ (x ≠ o → v = x-o) := by
    by_cases he : x = o
    · exact ⟨Plane.mk 1 0, by intro h; simpa using congrArg (fun z : Plane => z 0) h,
        fun hn => (hn he).elim⟩
    exact ⟨x-o,sub_ne_zero.mpr he,fun _ => rfl⟩
  obtain ⟨t,ht,he⟩ := ray_frontier hk hx hv
  refine ⟨_,he,?_⟩
  by_cases h : x = o
  · rw [h]; exact left_mem_segment _ _ _
  rw [hxv h, segment_eq_image' ℝ]
  refine ⟨(1+t)⁻¹,⟨by positivity,inv_le_one_of_one_le₀ (by linarith)⟩,?_⟩
  dsimp only
  rw [show x + t • (x-o) - o = (1+t) • (x-o) by rw [add_smul,one_smul]; abel,
    inv_smul_smul₀ (by positivity : (1+t) ≠ 0)]
  abel

lemma fan_segment (o a b : Plane) :
    fan o (segment ℝ a b) = (fun x => x + o) '' tri (a-o) (b-o) := by
  ext z
  constructor
  · rintro ⟨x,⟨s,t,hs,ht,hst,rfl⟩,h⟩
    rw [segment_eq_image' ℝ] at h
    obtain ⟨u,hu,rfl⟩ := h
    refine ⟨_,⟨u*s,u*t,mul_nonneg hu.1 hs,mul_nonneg hu.1 ht,
      by rw [← mul_add,hst,mul_one]; exact hu.2,rfl⟩,?_⟩
    have he : s • o + t • o = o := by rw [← add_smul,hst,one_smul]
    rw [mul_smul,mul_smul,← smul_add, smul_sub,smul_sub,
      show s • a - s • o + (t • b - t • o) = s • a + t • b - o by
        rw [show s • a - s • o + (t • b - t • o) = s • a + t • b - (s • o + t • o) by abel, he]]
    abel
  · rintro ⟨_,⟨s,t,hs,ht,hst,rfl⟩,rfl⟩
    rcases (add_nonneg hs ht).eq_or_lt with h|h
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simp only [hs0,ht0,zero_smul,zero_smul,zero_add,zero_add]
      exact ⟨a,left_mem_segment _ _ _,left_mem_segment _ _ _⟩
    let u := s+t
    have hu : u ≠ 0 := h.ne'
    refine ⟨_,⟨s/u,t/u,div_nonneg hs h.le,div_nonneg ht h.le,
      by rw [← add_div,div_self hu],rfl⟩,?_⟩
    rw [segment_eq_image' ℝ]
    refine ⟨u,⟨h.le,hst⟩,?_⟩
    dsimp only
    rw [smul_sub,smul_add,← mul_smul,← mul_smul,mul_div_cancel₀ _ hu,mul_div_cancel₀ _ hu,
      smul_sub,smul_sub,show u • o = s • o + t • o from add_smul _ _ _]
    abel

lemma fan_volume (o a b : Plane) :
    volume (fan o (segment ℝ a b)) = ENNReal.ofReal (|det (a-o) (b-o)| / 2) := by
  rw [fan_segment, image_add_right, measure_preimage_add_right, tri_volume]

lemma same_ray {z : Plane} (ho : o ∈ interior (convexHull ℝ V))
    {E D : Set Plane} (he : Face V E) (hd : Face V D) (hx : x ∈ E) (hy : y ∈ D)
    (hz : z ≠ o) (hxz : z ∈ segment ℝ o x) (hyz : z ∈ segment ℝ o y) : x = y := by
  rw [segment_eq_image' ℝ] at hxz hyz
  obtain ⟨s,hs,rfl⟩ := hxz
  obtain ⟨t,ht,eq⟩ := hyz
  have heq : t • (y-o) = s • (x-o) := add_left_cancel eq
  have le {a b : Plane} {u v : ℝ} {F G : Set Plane}
      (hf : Face V F) (hg : Face V G) (ha : a ∈ F) (hb : b ∈ G) (hv : 0 ≤ v)
      (e : v • (b-o) = u • (a-o)) : u ≤ v := by
    obtain ⟨f,r,hf,hi,rfl,_⟩ := hf
    obtain ⟨_,_,_,_,rfl,_⟩ := hg
    have hle : convexHull ℝ V ⊆ {p | f p ≤ r} :=
      convexHull_min hf (convex_halfSpace_le f.isLinear _)
    have hle' : f b ≤ r := hle hb.1
    have ha' : f a = r := ha.2
    have hh := congrArg f e
    rw [map_smul,map_smul,map_sub,map_sub,smul_eq_mul,smul_eq_mul,ha'] at hh
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (hi _ ho))
    rw [← hh]
    exact mul_le_mul_of_nonneg_left (by linarith) hv
  have ts := (le he hd hx hy ht.1 heq).antisymm (le hd he hy hx hs.1 heq.symm)
  have hn : s ≠ 0 := by intro h; apply hz; simp [h]
  rw [← ts] at heq
  have hh := smul_right_injective Plane hn heq.symm
  exact sub_left_inj.mp hh

end Hull
