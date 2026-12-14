import Strip
open ConnLean Schoenflies Set MeasureTheory
noncomputable section
namespace Hull.Walk

variable {n : ℕ} {V : Set Plane} {u : Fin (n+1) → ℝ}
  {f : Faces V → Plane →L[ℝ] ℝ} {v : Plane} {p q : Chain n}

structure Arc (u : Fin (n+1) → ℝ) (f : Faces V → Plane →L[ℝ] ℝ) (v : Plane) (p : Chain n)
    : Prop where
  atPoint : Follows u f v p
  ker : Side.Kernel X v
  face : ∀ i, ∃ j : Faces V, 0 < f j v ∧ edge p i ⊆ j.val

lemma Arc.on (a : Arc u f v p) {i : Fin n} {x : Plane} (hx : x ∈ edge p i) : OnSide f v x := by
  obtain ⟨j,h,k⟩ := a.face i
  exact ⟨j,h,k hx⟩

lemma Arc.range (a : Arc u f v p) (h : Strip V u) {i : Fin n} {x : Plane} (hx : x ∈ edge p i) :
    X x ∈ Icc (u i.castSucc) (u i.succ) := by
  have t : X x ∈ X '' segment ℝ (p i.castSucc) (p i.succ) := mem_image_of_mem _ hx
  rwa [project_seg,(a.atPoint _).2,(a.atPoint _).2,uIcc_of_le (h.mono (Fin.castSucc_le_succ i))] at t

lemma Arc.touch (a : Arc u f v p) (h : Strip V u) (m : Side.Maximal V f)
    {i j : Fin n} (ne : i ≠ j) : (edge p i ∩ edge p j).Subsingleton := by
  wlog e : i < j
  · rw [inter_comm]; exact this a h m ne.symm (lt_of_le_of_ne (not_lt.mp e) ne.symm)
  intro x hx y hy
  have sep := h.mono (show i.succ ≤ j.castSucc from e)
  exact (a.on hx.1).unique (a.on hy.1) m a.ker (by
    linarith [(a.range h hx.1).2,(a.range h hx.2).1,(a.range h hy.1).2,(a.range h hy.2).1])

def bridge (p q : Chain n) (i : Fin (n+1)) := segment ℝ (p i) (q i)

lemma bridge_x (a : Follows u f up p) (b : Follows u f (-up) q)
    {i : Fin (n+1)} {x : Plane} (hx : x ∈ bridge p q i) : X x = u i := by
  have t : X x ∈ X '' segment ℝ (p i) (q i) := mem_image_of_mem _ hx
  rwa [project_seg,(a _).2,(b _).2,uIcc_self,mem_singleton_iff] at t

lemma Arc.meet {r : Chain n} (c : Arc u f v r) (m : Side.Maximal V f)
    (a : Follows u f up p) (b : Follows u f (-up) q)
    (i : Fin n) (j : Fin (n+1)) : (edge r i ∩ bridge p q j).Subsingleton := by
  intro x hx y hy
  exact (c.on hx.1).unique (c.on hy.1) m c.ker
    ((bridge_x a b hx.2).trans (bridge_x a b hy.2).symm)

def endIndex (n : ℕ) (b : Bool) : Fin (n+1) := if b then Fin.last n else 0

lemma bridge_disjoint (h : Strip V u) (hn : (interior (convexHull ℝ V)).Nonempty)
    (a : Follows u f up p) (b : Follows u f (-up) q) {i j : Bool} (ne : i ≠ j) :
    (bridge p q (endIndex n i) ∩ bridge p q (endIndex n j)).Subsingleton := by
  intro x hx
  obtain ⟨z,hz⟩ := hn
  have lt := lt_trans (h.bounds.2 hz).1 (h.bounds.2 hz).2
  have eq := (bridge_x a b hx.1).symm.trans (bridge_x a b hx.2)
  cases i <;> cases j <;> simp [endIndex,ne,lt.ne,lt.ne.symm] at *

lemma bridge_boundary (h : Strip V u) (m : Side.Maximal V f)
    (a : Follows u f up p) (b : Follows u f (-up) q) (i : Bool) :
    bridge p q (endIndex n i) ⊆ frontier (convexHull ℝ V) := by
  intro x hx
  refine ⟨subset_closure ((convex_convexHull ℝ V).segment_subset
    ((a _).1.mem m) ((b _).1.mem m) hx),fun hi => ?_⟩
  have t : X x ∈ Ioo (u 0) (u (Fin.last n)) := h.bounds.2 hi
  rw [bridge_x a b hx] at t
  cases i
  · exact (lt_irrefl _) t.1
  exact (lt_irrefl _) t.2

end Hull.Walk
#print axioms Hull.Walk.Arc.touch
