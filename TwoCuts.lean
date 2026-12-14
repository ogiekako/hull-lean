import MotionCompact
open ConnLean Schoenflies Set MeasureTheory Filter Topology
noncomputable section
namespace Hull.Cuts

def Free (e : ℝ) : Prop :=
  ∀ g : PlaneRigidMotion, Disjoint (P e) (g.apply '' interior (Q e)) →
    volume (convexHull ℝ (P e ∪ g.apply '' Q e)) ≤ ENNReal.ofReal 6 → g.apply = id

def Fixed (e : ℝ) : Prop :=
  ∀ f g : PlaneRigidMotion, Disjoint (f.apply '' Ps e) (g.apply '' interior (Qs e)) →
    f.apply '' Ps e ⊆ T → g.apply '' Qs e ⊆ T → f.apply = id ∧ g.apply = id

lemma threshold {R : ℝ → Prop}
    (h : ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) → (∀ n, e n ≤ 1/4) → (∀ n, ¬ R (e n)) → False) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e ≤ δ → R e := by
  by_contra! bad
  choose e hp hu hn using fun n : ℕ => bad (min (1/4) (1/(n+1:ℝ))) (by positivity)
  exact h e (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (hp i).le) (fun i => (le_min_iff.mp (hu i)).2))
    (fun i => (le_min_iff.mp (hu i)).1) hn

lemma free_threshold : ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e ≤ δ → Free e := by
  apply threshold
  intro e he hu hn
  unfold Free at hn
  push Not at hn
  choose G hd hv bad using hn
  have bd (n) : ‖(G n).trans‖ ≤ 100 :=
    free_bound (by linarith [hu n] : e n ≤ 1/2) (convex_convexHull _ _) (hv n)
      (subset_union_left.trans (subset_convexHull ℝ _))
      (subset_union_right.trans (subset_convexHull ℝ _))
  obtain ⟨g,φ,hm,hg⟩ := motion_subseq bd
  have hf : Converges (fun _ => still) still := tendsto_const_nhds
  have lim := free_limit (he.comp hm.tendsto_atTop) hf hg
    (fun n => by simpa only [Function.comp_apply,still_apply,image_id] using hd (φ n))
    (fun n => convex_convexHull ℝ (P (e (φ n)) ∪ (G (φ n)).apply '' Q (e (φ n))))
    (fun n => hv (φ n)) (fun n => by
      rw [still_apply,image_id]
      exact subset_union_left.trans (subset_convexHull ℝ _))
    (fun n => subset_union_right.trans (subset_convexHull ℝ _))
  obtain ⟨n,hc,hb⟩ := (small_eventually hg (lim.trans still_apply)).exists
  let k := G (φ n)
  change err k ≤ _ at hb
  unfold err at hb
  have near : Near k := by
    have := abs_nonneg (k.trans 0)
    have := abs_nonneg (k.trans 1)
    have := abs_nonneg (k.rot 1)
    exact ⟨hc,by linarith,by linarith,by linarith⟩
  exact bad (φ n) (funext (free_local (by linarith [hu (φ n)] : e (φ n) ≤ 1/2)
    near (hd _) (hv _)))

lemma fixed_threshold : ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e ≤ δ → Fixed e := by
  apply threshold
  intro e he hu hn
  unfold Fixed at hn
  -- Keep the negated conjunction intact.
  have counter (n) : ∃ f g : PlaneRigidMotion,
      Disjoint (f.apply '' Ps (e n)) (g.apply '' interior (Qs (e n))) ∧
      f.apply '' Ps (e n) ⊆ T ∧ g.apply '' Qs (e n) ⊆ T ∧ ¬(f.apply = id ∧ g.apply = id) := by
    by_contra! h
    exact hn n (fun f g hd hp hq => h f g hd hp hq)
  choose F G hd hp hq bad using counter
  have bf (n) : ‖(F n).trans‖ ≤ 100 :=
    anchor (x := A) ((plane_bound (by norm_num [A] : |A 0| ≤ 4) (by norm_num [A])).trans (by norm_num))
      (hp n ⟨A,by norm_num [Ps,T,A]; linarith [hu n],rfl⟩)
  have bg (n) : ‖(G n).trans‖ ≤ 100 :=
    anchor (x := B) ((plane_bound (by norm_num [B] : |B 0| ≤ 4) (by norm_num [B])).trans (by norm_num))
      (hq n ⟨B,by norm_num [Qs,T,B]; linarith [hu n],rfl⟩)
  obtain ⟨f,φ,hm,hf⟩ := motion_subseq bf
  obtain ⟨g,ψ,hk,hg⟩ := motion_subseq (F := G ∘ φ) (fun n => bg (φ n))
  let σ := φ ∘ ψ
  have cf : Converges (F ∘ σ) f := Tendsto.comp hf hk.tendsto_atTop
  have cg : Converges (G ∘ σ) g := hg
  have lim := fixed_limit (he.comp (hm.comp hk).tendsto_atTop) cf cg
    (fun n => hd (σ n)) (fun n => hp (σ n)) (fun n => hq (σ n))
  obtain ⟨n,⟨c,u⟩,d,v⟩ := ((small_eventually cf lim.1).and (small_eventually cg lim.2)).exists
  have tiny := max_le u v
  obtain ⟨a,b⟩ := fixed_local (hu (σ n)) ⟨c,le_max_left _ _,tiny⟩ ⟨d,le_max_right _ _,tiny⟩
    (hd (σ n)) (hp (σ n)) (hq (σ n))
  exact bad (σ n) ⟨funext a,funext b⟩

/-- Both frames work with the same sufficiently small positive cut. -/
theorem two_cuts : ∃ δ : ℝ, 0 < δ ∧ ∀ e, 0 < e → e ≤ δ → Fixed e ∧ Free e := by
  obtain ⟨a,ha,h⟩ := fixed_threshold
  obtain ⟨b,hb,k⟩ := free_threshold
  exact ⟨min a b,lt_min ha hb,fun e he hu =>
    ⟨h e he (le_min_iff.mp hu).1,k e he (le_min_iff.mp hu).2⟩⟩

end Hull.Cuts
#print axioms Hull.Cuts.two_cuts
