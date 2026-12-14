import LimitBody

open ConnLean Schoenflies Set MeasureTheory Filter Topology
noncomputable section
namespace Hull.Cuts

def params (g : PlaneRigidMotion) := (g.rot,g.trans)
def Converges (F : ℕ → PlaneRigidMotion) (f : PlaneRigidMotion) :=
  Tendsto (fun n => params (F n)) atTop (𝓝 (params f))

variable {F G : ℕ → PlaneRigidMotion} {f g : PlaneRigidMotion} {e : ℕ → ℝ}

lemma inverse_cont (h : Converges F f) (x : Plane) :
    Tendsto (fun n => (F n).inv.apply x) atTop (𝓝 (f.inv.apply x)) := by
  let k (p : Plane × Plane) := Plane.mk (p.1 0 * x 0 - -p.1 1 * x 1)
    (-p.1 1 * x 0 + p.1 0 * x 1) + -Plane.mk (p.1 0 * p.2 0 + p.1 1 * p.2 1)
      (-p.1 1 * p.2 0 + p.1 0 * p.2 1)
  have hc : Continuous k := by
    suffices hh : Continuous (fun p => (k p).ofLp) from
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hh
    apply continuous_pi
    intro i
    fin_cases i <;> simp [k] <;> fun_prop
  unfold Converges at h
  have ht := (hc.tendsto (params f)).comp h
  exact ht

def Persists (U : Set Plane) (S : ℝ → Set Plane) :=
  ∀ ⦃y : ℕ → Plane⦄ ⦃x : Plane⦄ ⦃d : ℕ → ℝ⦄, Tendsto y atTop (𝓝 x) →
    Tendsto d atTop (𝓝 0) → x ∈ interior (convexHull ℝ U) →
    ∀ᶠ n in atTop, y n ∈ interior (S (d n))

lemma persists_cut {U : Set Plane} {S : ℝ → Set Plane} (k : Plane →L[ℝ] ℝ)
    (surj : Function.Surjective k) (r : ℝ → ℝ) (cr : Continuous r)
    (bound : ∀ p ∈ U, k p ≤ r 0)
    (inc : ∀ d, convexHull ℝ U ∩ {p | k p ≤ r d} ⊆ S d) : Persists U S := by
  intro y x d hy hd hx
  have sub : convexHull ℝ U ⊆ k ⁻¹' Iic (r 0) := convexHull_min bound (convex_halfSpace_le k.isLinear _)
  have hi := interior_mono sub hx
  rw [k.interior_preimage surj,interior_Iic] at hi
  have lt := (k.continuous.tendsto x).comp hy
  have rt := (cr.tendsto 0).comp hd
  have ev := (lt.prodMk_nhds rt).eventually
    ((isOpen_lt continuous_fst continuous_snd).eventually_mem
      (show (k x,r 0) ∈ {z : ℝ × ℝ | z.1 < z.2} from hi))
  filter_upwards [hy (isOpen_interior.mem_nhds hx),
    ev] with n h hn
  exact interior_mono (inc _) (by
    rw [interior_inter]
    exact ⟨h,interior_maximal (fun z h' => (show k z < r (d n) from h').le : {p | k p < r (d n)} ⊆ {p | k p ≤ r (d n)})
      (isOpen_lt k.continuous continuous_const) hn⟩)

lemma below : convexHull ℝ V ⊆ {x ∈ T | x 1 ≤ x 0} := by
  apply convexHull_min
  · intro x hx
    simp only [V,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> norm_num [T,A,D]
  apply T_convex.inter
  intro x hx y hy a b ha hb hab
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma above : convexHull ℝ W ⊆ {x ∈ T | x 0 ≤ x 1} := by
  apply convexHull_min
  · intro x hx
    simp only [W,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> norm_num [T,D,B]
  apply T_convex.inter
  intro x hx y hy a b ha hb hab
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

abbrev coord (i : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj i

lemma persists_P : Persists V P := by
  apply persists_cut (coord 1) (fun x => ⟨Plane.mk 0 x,rfl⟩)
    (fun d => (1-d)*12/7) (by fun_prop)
  · rintro x (rfl|rfl|h) <;> simp_all [coord,A,D] <;> norm_num
  exact fun _ _ h => ⟨(below h.1).1,(below h.1).2,h.2⟩

lemma persists_Q : Persists W Q := by
  apply persists_cut (coord 0) (fun x => ⟨Plane.mk x 0,rfl⟩)
    (fun d => (1-d)*12/7) (by fun_prop)
  · rintro x (rfl|rfl|h) <;> simp_all [coord,B,D] <;> norm_num
  exact fun _ _ h => ⟨(above h.1).1,(above h.1).2,h.2⟩

lemma persists_Ps : Persists V Ps := by
  apply persists_cut (-coord 0) (fun x => ⟨Plane.mk (-x) 0,neg_neg x⟩)
    (fun d => -d) (by fun_prop)
  · intro x hx
    exact neg_le_neg (below (subset_convexHull ℝ V hx)).1.1
  exact fun _ _ h => ⟨(below h.1).1,(below h.1).2,le_of_neg_le_neg h.2⟩

lemma persists_Qs : Persists W Qs := by
  apply persists_cut (-coord 1) (fun x => ⟨Plane.mk 0 (-x),neg_neg x⟩)
    (fun d => -d) (by fun_prop)
  · intro x hx
    exact neg_le_neg (above (subset_convexHull ℝ W hx)).1.2.1
  exact fun _ _ h => ⟨(above h.1).1,(above h.1).2,le_of_neg_le_neg h.2⟩

variable {U : Set Plane} {S R : ℝ → Set Plane}

lemma Persists.moved (hs : Persists U S) (he : Tendsto e atTop (𝓝 0)) (hf : Converges F f)
    {x : Plane} (hx : x ∈ interior (piece f U)) :
    ∀ᶠ n in atTop, x ∈ (F n).apply '' interior (S (e n)) := by
  rw [piece_interior] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  have ht := inverse_cont hf (f.apply y)
  rw [f.left_inv] at ht
  exact (hs ht he hy).mono fun n hn => ⟨_,hn,(F n).right_inv _⟩

lemma Persists.enclosed (hs : Persists U S) (hn : (interior (piece f U)).Nonempty)
    (he : Tendsto e atTop (𝓝 0)) (hf : Converges F f) {H : ℕ → Set Plane}
    (inc : ∀ n, (F n).apply '' S (e n) ⊆ H n) :
    piece f U ⊆ closure (eventualBody H) := by
  have sub : interior (piece f U) ⊆ eventualBody H := fun _ hx =>
    (hs.moved he hf hx).mono fun n h => inc n (image_mono interior_subset h)
  have hi := closure_mono sub
  rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hn] at hi
  exact subset_closure.trans hi

lemma limit_disjoint (hs : Persists V S) (hr : Persists W R)
    (he : Tendsto e atTop (𝓝 0)) (hf : Converges F f) (hg : Converges G g)
    (hd : ∀ n, Disjoint ((F n).apply '' S (e n)) ((G n).apply '' interior (R (e n)))) :
    Disjoint (interior (piece f V)) (interior (piece g W)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨n,h,k⟩ := ((hs.moved he hf hx).and (hr.moved he hg hy)).exists
  exact disjoint_left.mp (hd n) (image_mono interior_subset h) k

theorem free_limit (he : Tendsto e atTop (𝓝 0)) (hf : Converges F f) (hg : Converges G g)
    (hd : ∀ n, Disjoint ((F n).apply '' P (e n)) ((G n).apply '' interior (Q (e n))))
    {H : ℕ → Set Plane} (hc : ∀ n, Convex ℝ (H n)) (hb : ∀ n, volume (H n) ≤ ENNReal.ofReal 6)
    (hp : ∀ n, (F n).apply '' P (e n) ⊆ H n) (hq : ∀ n, (G n).apply '' Q (e n) ⊆ H n) :
    g.apply = f.apply := by
  have dis := limit_disjoint persists_P persists_Q he hf hg hd
  have cv := (eventual_convex hc).closure
  have ht := tile_of_area cv (eventual_area hc hb)
    (persists_P.enclosed (nonempty_left f) he hf hp)
    (persists_Q.enclosed (nonempty_right g) he hg hq) dis
  exact tile_match (nonempty_left f) (nonempty_right g) dis (ht.symm ▸ cv : Convex ℝ (piece f V ∪ piece g W))

theorem fixed_limit (he : Tendsto e atTop (𝓝 0)) (hf : Converges F f) (hg : Converges G g)
    (hd : ∀ n, Disjoint ((F n).apply '' Ps (e n)) ((G n).apply '' interior (Qs (e n))))
    (hp : ∀ n, (F n).apply '' Ps (e n) ⊆ T) (hq : ∀ n, (G n).apply '' Qs (e n) ⊆ T) :
    f.apply = id ∧ g.apply = id := by
  have dis := limit_disjoint persists_Ps persists_Qs he hf hg hd
  have sub : closure (eventualBody (fun _ => T)) ⊆ T := by
    have h : IsClosed T := by rw [T_tri]; exact (compact_tri _ _).isClosed
    exact closure_minimal (fun _ hx => hx.exists.choose_spec) h
  exact fixed_tile (nonempty_left f) (nonempty_right g) dis (tile_of_area T_convex volume_T.le
    ((persists_Ps.enclosed (nonempty_left f) he hf hp).trans sub)
    ((persists_Qs.enclosed (nonempty_right g) he hg hq).trans sub) dis)

end Hull.Cuts
#print axioms Hull.Cuts.free_limit
#print axioms Hull.Cuts.fixed_limit
