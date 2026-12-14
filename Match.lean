import Tiling
open ConnLean Schoenflies Schoenflies.Plane Set
noncomputable section
namespace Hull.Cuts

def A := Plane.mk 3 0
def B := Plane.mk 0 4
def D := Plane.mk (12/7) (12/7)
def V : Set Plane := {0,A,D}
def W : Set Plane := {0,D,B}

lemma match_length {x y u v : Plane} (hx : x ∈ V) (hy : y ∈ V)
    (hu : u ∈ W) (hv : v ∈ W) (hne : x ≠ y) (hne' : u ≠ v)
    (he : dist x y = dist u v) :
    ((x = 0 ∧ y = D) ∨ (x = D ∧ y = 0)) ∧
    ((u = 0 ∧ v = D) ∨ (u = D ∧ v = 0)) := by
  have eq := ((lengthTest_iff x y _).mpr rfl).2.symm.trans
    ((lengthTest_iff u v _).mpr he).2
  simp only [V,W,mem_insert_iff,mem_singleton_iff] at hx hy hu hv
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> try contradiction
  all_goals
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> try contradiction
  all_goals norm_num [A,B,D] at eq
  all_goals simp

variable {f g : PlaneRigidMotion}

lemma match_endpoints {a b : Plane} (ha : a ∈ f.apply '' V ∩ g.apply '' W)
    (hb : b ∈ f.apply '' V ∩ g.apply '' W) (ne : a ≠ b) :
    segment ℝ a b = segment ℝ (f.apply 0) (f.apply D) ∧
      ((g.apply 0 = f.apply 0 ∧ g.apply D = f.apply D) ∨
       (g.apply 0 = f.apply D ∧ g.apply D = f.apply 0)) := by
  obtain ⟨⟨x,hx,rfl⟩,u,hu,eu⟩ := ha
  obtain ⟨⟨y,hy,rfl⟩,v,hv,ev⟩ := hb
  have eq : dist x y = dist u v := by rw [← f.isometry.dist_eq,← g.isometry.dist_eq u v,eu,ev]
  have h := match_length hx hy hu hv (fun e => ne (congrArg f.apply e))
    (fun e => ne (eu.symm.trans ((congrArg g.apply e).trans ev))) eq
  rcases h with ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩),(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;>
    constructor <;> first | rfl | exact segment_symm .. | exact Or.inl ⟨eu,ev⟩ |
      exact Or.inl ⟨ev,eu⟩ | exact Or.inr ⟨eu,ev⟩ | exact Or.inr ⟨ev,eu⟩

lemma agree (h : g.apply 0 = f.apply 0) (k : g.apply D = f.apply D) :
    g.apply = f.apply := by
  have tr : g.trans = f.trans := by
    ext i
    have w := congrArg (fun z : Plane => z i) h
    fin_cases i <;> simpa [PlaneRigidMotion.apply] using w
  have l := congrArg (fun z : Plane => z 0) k
  have r := congrArg (fun z : Plane => z 1) k
  simp [PlaneRigidMotion.apply,D,tr] at l r
  have a : g.rot 0 = f.rot 0 := by linarith
  have b : g.rot 1 = f.rot 1 := by linarith
  funext x
  ext i; fin_cases i <;> simp [PlaneRigidMotion.apply,a,b,tr]

lemma reversed (h : g.apply 0 = f.apply D) (k : g.apply D = f.apply 0) :
    g.apply B = f.apply (D-B) := by
  have l := congrArg (fun z : Plane => z 0) h
  have r := congrArg (fun z : Plane => z 1) h
  have l' := congrArg (fun z : Plane => z 0) k
  have r' := congrArg (fun z : Plane => z 1) k
  simp [PlaneRigidMotion.apply,D] at l r l' r'
  ext i; fin_cases i <;> simp [PlaneRigidMotion.apply,D,B] <;> linarith

lemma moved_chord {U : Set Plane} {p q z : Plane}
    (hp : f.apply p ∈ U) (hq : f.apply q ∈ U) (hz : z ∈ segment ℝ p q) :
    f.apply z ∈ convexHull ℝ U := by
  have sub := (convex_convexHull ℝ U).segment_subset
    (subset_convexHull ℝ U hp) (subset_convexHull ℝ U hq)
  rw [← f.image_segment] at sub
  exact sub ⟨z,hz,rfl⟩

theorem tile_match
    (hp : (interior (convexHull ℝ (f.apply '' V))).Nonempty)
    (hq : (interior (convexHull ℝ (g.apply '' W))).Nonempty)
    (hd : Disjoint (interior (convexHull ℝ (f.apply '' V))) (interior (convexHull ℝ (g.apply '' W))))
    (hc : Convex ℝ (convexHull ℝ (f.apply '' V) ∪ convexHull ℝ (g.apply '' W))) :
    g.apply = f.apply := by
  obtain ⟨a,ha,b,hb,ne,h⟩ := shared_edge ((show V.Finite by simp [V]).image _)
    ((show W.Finite by simp [W]).image _) hp hq hd hc
  obtain ⟨eq,good|bad⟩ := match_endpoints ha hb ne
  · exact agree good.1 good.2
  let p := Plane.mk (12/7) 0
  have l : f.apply p ∈ convexHull ℝ (f.apply '' V) := by
    apply moved_chord (p := 0) (q := A)
    · exact ⟨_,by simp [V],rfl⟩
    · exact ⟨_,by simp [V],rfl⟩
    exact ⟨3/7,4/7,by norm_num,by norm_num,by norm_num,by ext i; fin_cases i <;> norm_num [A,p]⟩
  have r : f.apply p ∈ convexHull ℝ (g.apply '' W) := by
    apply moved_chord (p := D) (q := D-B)
    · exact ⟨0,by simp [W],bad.1⟩
    · exact ⟨B,by simp [W],reversed bad.1 bad.2⟩
    exact ⟨4/7,3/7,by norm_num,by norm_num,by norm_num,by ext i; fin_cases i <;> norm_num [D,B,p]⟩
  rw [eq,← f.image_segment] at h
  have sub := h.subset (show f.apply p ∈ _ ∩ _ from ⟨l,r⟩)
  obtain ⟨w,⟨s,t,_,_,_,ew⟩,hw⟩ := sub
  have e := ew.trans (f.isometry.injective hw)
  have e₀ := congrArg (fun z : Plane => z 0) e
  have e₁ := congrArg (fun z : Plane => z 1) e
  simp [D,p] at e₀ e₁
  linarith

end Hull.Cuts
#print axioms Hull.Cuts.tile_match
