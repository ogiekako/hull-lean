import AddressTM
open ConnLean
namespace Hull.QF
variable {D : Type} {e : Context D} {d : D → ConnInstance}
  {n : D → ℕ}

lemma BuildsPoint.weaken {p : ∀ x, Point (n x)} (h : BuildsPoint e p)
    {α : Type} {ι : D → Type} (a : α → List Bool) (j : ∀ x, ι x → α) :
    BuildsPoint (e.extend a j) (n := fun x => n x.1) (fun x => p x.1) :=
  ⟨⟨h.1.1.weaken a j,h.1.2.weaken a j⟩,⟨h.2.1.weaken a j,h.2.2.weaken a j⟩⟩

abbrev ids (d : D → ConnInstance) (x : D) := vid (d x)
abbrev slotId (d : D → ConnInstance) (x : D) (i : Slot (d x)) := i.val
abbrev pieceId (d : D → ConnInstance) (x : D) (i : Fin (d x).n) := i.val
abbrev pt (d : ConnInstance) := moved d (rotation d) (shift d)

namespace Ready
lemma onVertex (h : Ready e d) {p : ∀ x, Point (count (d x))} (hp : BuildsPoint e p) :
    Writes e (fun x => someOf fun j => (p x).equal (pt (d x) j)) := by
  apply Writes.someTM (j := ids d) h.vertices (HasPolySplitter.prod splitEncRawRatPt)
  have g := h.lift encVid (ids d)
  exact (hp.weaken encVid (ids d)).equal g.vars
    (g.vertex (v := fun p => p.2) (Fast.bound _ _ _))

lemma supportTM (h : Ready e d) {a b : ∀ x, Point (count (d x))}
    (ha : BuildsPoint e a) (hb : BuildsPoint e b) :
    Writes e (fun x => every fun k => ((b x-a x).cross (pt (d x) k-a x)).le 0) := by
  apply Writes.everyTM (j := ids d) h.vertices (HasPolySplitter.prod splitEncRawRatPt)
  have g := h.lift encVid (ids d)
  have v := g.vertex (v := fun p => p.2) (Fast.bound _ _ _)
  have l := (hb.sub h.vars ha).weaken encVid (ids d)
  exact (l.cross g.vars (v.sub g.vars (ha.weaken encVid (ids d)))).le g.vars g.vars.zero

lemma coveredTM (h : Ready e d) {a b : ∀ x, Point (count (d x))}
    (ha : BuildsPoint e a) (hb : BuildsPoint e b) : Writes e (fun x => someOf fun i =>
      .and ((a x).between (first (d x) i) (last (d x) i))
        ((b x).between (first (d x) i) (last (d x) i))) := by
  apply Writes.someTM (j := slotId d) h.slots splitEncNat
  have g := h.lift encNat (slotId d)
  have i := Fast.bound e encNat (slotId d)
  have a' := ha.weaken encNat (slotId d)
  have b' := hb.weaken encNat (slotId d)
  have s := g.start (k := fun p => p.2) i
  have t := g.finish (k := fun p => p.2) i
  exact (a'.between g.vars s t).and (b'.between g.vars s t)

lemma sumTM (h : Ready e d) : Builds e (fun x => total (value (d x))) := by
  refine Builds.totalTM (m := fun x => Fintype.card (Index (d x)) ^ 2)
    (f := fun x => value (d x)) h.slots ?_
  have t := (h.lift encNat (slotId d)).slotVar (k := fun p => p.2) (Fast.bound e encNat (slotId d)) 4
  exact t

set_option maxHeartbeats 800000 in
lemma edgeTM (h : Ready e d) (c : Cost) {L : D → ℚ} (hl : Fast e encRat L) :
    Writes e (fun x => edges c (pt (d x)) (center (d x))
      (first (d x)) (last (d x)) (value (d x)) (L x)) := by
  unfold edges
  apply Writes.and
  · apply Writes.everyTM (j := slotId d) h.slots splitEncNat
    have g := h.lift encNat (slotId d)
    have i := Fast.bound e encNat (slotId d)
    have s := g.start (k := fun p => p.2) i
    have t := g.finish (k := fun p => p.2) i
    have l := g.slotVar (k := fun p => p.2) i 4
    exact (g.onVertex s).and ((g.onVertex t).and (g.origin.cost c g.vars s t l))
  apply Writes.and
  · apply Writes.everyTM (j := ids d) h.vertices (HasPolySplitter.prod splitEncRawRatPt)
    have g := h.lift encVid (ids d)
    let d' := fun p : (x : D) × Index (d x) => d p.1
    apply Writes.everyTM (j := ids d') g.vertices (HasPolySplitter.prod splitEncRawRatPt)
    have t := g.lift encVid (ids d')
    have a := (g.vertex (v := fun p => p.2) (Fast.bound _ _ _)).weaken encVid (ids d')
    have b := t.vertex (v := fun p => p.2) (Fast.bound _ _ _)
    exact (a.equal t.vars b).or ((t.supportTM a b).neg.or (t.coveredTM a b))
  · exact h.sumTM.le h.vars (Builds.rat h.vars hl)

end Ready
end Hull.QF
#print axioms Hull.QF.Ready.edgeTM
