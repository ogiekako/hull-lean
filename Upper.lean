import SeparationTM
open ConnLean
namespace Hull
namespace QF
lemma build_tm (f : Family) (r : Motion) (c : Cost) :
    Writes (root f) (fun x => build x.data r c x.budget) := by
  have h := ready f
  have l := fast_root (budget_tm (f := f))
  unfold build
  apply Writes.and (h.vars.zero.le h.vars (Builds.rat h.vars l))
  refine Writes.and ?_ (h.separationTM.and (h.edgeTM c l))
  apply Writes.everyTM (j := pieceId (@Input.data f)) h.pieces splitEncNat
  have g := h.lift encNat (pieceId (@Input.data f))
  exact (g.rot (i := fun p => p.2) (Fast.bound _ _ _)).unitTM r g.vars
end QF

/-- Theorem 1.1: common ETR upper bound, including the weaker bound for HPP under translations. -/
theorem toETR_tm (f : Family) (r : Motion) (c : Cost) :
    PolyTM (@encode f) etr.code (toETR r c) := by
  have h := QF.Fast.realize (QF.build_tm f r c) (PolyTM.id (@encode f))
  obtain ⟨v⟩ := variableCount_tm (f := f)
  have count : PolyTM (@encode f) id (fun x => encUnary (QF.count x.data)) :=
    ⟨⟨v.toTM2ComputableAux,v.time,fun x => v.outputsFun x⟩⟩
  obtain ⟨m⟩ := PolyTM.append_bits count h
  exact ⟨⟨m.toTM2ComputableAux,m.time,fun x => m.outputsFun x⟩⟩

theorem etr_upper (r : Motion) (c : Cost) (f : Family) : Reduces (problem r c f) etr :=
  ⟨⟨toETR r c,toETR_correct r c,Classical.choice (toETR_tm f r c)⟩⟩

theorem classification_remaining : Classification ↔
    Reduces etr (problem .translation .area .convex) ∧
    (∀ c, Reduces etr (problem .rigid c .convex)) ∧
    Hard .translation .perimeter (problem .translation .perimeter .convex) ∧
    OracleNP posSLP (problem .translation .perimeter .simple) := by
  rw [classification_iff]
  constructor
  · rintro ⟨h,u⟩
    exact ⟨h .translation .area etr (Reduces.refl _),fun c => h .rigid c etr (Reduces.refl _),
      h .translation .perimeter,u .translation .perimeter⟩
  · rintro ⟨a,b,h,u⟩
    constructor
    · rintro (_|_) c
      · cases c
        · exact fun _ k => Reduces.trans k a
        · exact h
      · exact fun _ k => Reduces.trans k (b c)
    · rintro (_|_) c
      · cases c
        · exact etr_upper _ _ _
        · exact u
      · exact etr_upper _ _ _
end Hull
#print axioms Hull.etr_upper
#print axioms Hull.classification_remaining
