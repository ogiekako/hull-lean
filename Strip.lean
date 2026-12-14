import Slice
open ConnLean Schoenflies Set
noncomputable section
namespace Hull.Walk

variable {n : ℕ} {V : Set Plane} {u : Fin (n+1) → ℝ}
  {f : Faces V → Plane →L[ℝ] ℝ} {v : Plane} {p q : Chain n}

structure Strip (V : Set Plane) (u : Fin (n+1) → ℝ) : Prop where
  mono : Monotone u
  values : range u = X '' V

lemma Strip.gap (h : Strip V u) (i : Fin n) (z : Plane) (hz : z ∈ V) :
    X z ≤ u i.castSucc ∨ u i.succ ≤ X z := by
  obtain ⟨j,e⟩ := h.values.symm.subset (mem_image_of_mem X hz)
  rw [← e]
  rcases le_or_gt j i.castSucc with b|b
  · exact Or.inl (h.mono b)
  exact Or.inr (h.mono (show i.succ ≤ j from b))

lemma Strip.bounds (h : Strip V u) :
    convexHull ℝ V ⊆ X ⁻¹' Icc (u 0) (u (Fin.last n)) ∧
    interior (convexHull ℝ V) ⊆ X ⁻¹' Ioo (u 0) (u (Fin.last n)) := by
  have val (z : Plane) (hz : z ∈ V) : X z ∈ Icc (u 0) (u (Fin.last n)) := by
    obtain ⟨j,e⟩ := h.values.symm.subset (mem_image_of_mem X hz)
    rw [← e]
    exact ⟨h.mono (Fin.zero_le _),h.mono (Fin.le_last _)⟩
  have sub : convexHull ℝ V ⊆ X ⁻¹' Icc (u 0) (u (Fin.last n)) :=
    convexHull_min val ((convex_Icc _ _).linear_preimage X.toLinearMap)
  have t := interior_mono sub
  rw [X.interior_preimage (by exact fun r => ⟨Plane.mk r 0,rfl⟩),interior_Icc] at t
  exact ⟨sub,t⟩

def Follows (u : Fin (n+1) → ℝ) (f : Faces V → Plane →L[ℝ] ℝ) (v : Plane) (p : Chain n) :=
  ∀ i, OnSide f v (p i) ∧ X (p i) = u i

lemma Strip.chain [Fintype (Faces V)] (h : Strip V u) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (m : Side.Maximal V f)
    {a b : Faces V → Plane} (ends : ∀ i : Faces V, i.val = segment ℝ (a i) (b i))
    (ne : v ≠ 0) (zero : X v = 0) : ∃ p, Follows u f v p := by
  have one (i : Fin (n+1)) : ∃ x, OnSide f v x ∧ X x = u i := by
    obtain ⟨z,hz,e⟩ := h.values.subset (mem_range_self i)
    have a := subset_convexHull ℝ V hz
    exact slice hv hn ends m ne zero a a ⟨e.le,e.ge⟩
  exact Classical.skolem.mp one

lemma Strip.encloses (h : Strip V u) (m : Side.Maximal V f)
    (a : Follows u f up p) (b : Follows u f (-up) q) : Encloses V p q := by
  intro x hx
  obtain ⟨i,e⟩ := h.values.symm.subset (mem_image_of_mem X hx)
  exact ⟨i,bracket m hx (a i).1 (b i).1 ((a i).2.trans e) ((b i).2.trans e)⟩

def edge (p : Chain n) (i : Fin n) := segment ℝ (p i.castSucc) (p i.succ)

lemma Strip.edge_face [Fintype (Faces V)] (h : Strip V u) (hv : V.Finite)
    (hn : (interior (convexHull ℝ V)).Nonempty) (m : Side.Maximal V f)
    {a b : Faces V → Plane} (ends : ∀ i : Faces V, a i ∈ V ∧ b i ∈ V ∧ i.val = segment ℝ (a i) (b i))
    (ne : v ≠ 0) (zero : X v = 0) (ker : Side.Kernel X v)
    (c : Follows u f v p) (i : Fin n) : ∃ j : Faces V, 0 < f j v ∧ edge p i ⊆ j.val := by
  apply join hv hn ends m ne zero ker (c _).1 (c _).1
  · rw [(c _).2,(c _).2]; exact h.mono (Fin.castSucc_le_succ _)
  intro z hz
  rw [(c _).2,(c _).2]
  exact h.gap i z hz

end Hull.Walk
#print axioms Hull.Walk.Strip.edge_face
