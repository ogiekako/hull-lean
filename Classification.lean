import Hull

open ConnLean
namespace Hull

structure Problem where
  domain : Type
  code : domain → List Bool
  accepts : domain → Prop

def problem (r : Motion) (c : Cost) (f : Family) : Problem :=
  ⟨Input f, encode, Yes r c⟩

def Reduces (a b : Problem) :=
  Nonempty (PolyTimeTMReduction a.code b.code a.accepts b.accepts)

theorem Reduces.trans {a b c : Problem} (h : Reduces a b) (k : Reduces b c) : Reduces a c :=
  h.elim fun u => k.elim fun v => ⟨u.trans v⟩

theorem Reduces.refl (a : Problem) : Reduces a a :=
  ⟨⟨id, fun _ => Iff.rfl, Turing.idComputableInPolyTime a.code⟩⟩

structure Formula where
  n : ℕ
  φ : QFFormula n

def etr : Problem :=
  ⟨Formula, fun x => encUnary x.n ++ encQFFormula x.φ, fun x => ∃ y, x.φ.eval y⟩

/-- A transcript contains both the query and its guessed answer. -/
def transcript (p : Problem) : Problem :=
  ⟨p.domain × Bool, encProd p.code encBool, fun q => p.accepts q.1 ↔ q.2 = true⟩

def posSLP : Problem := ⟨SLP, encodeSLP, PosSLP.Accepted⟩

def OracleNP (o a : Problem) : Prop :=
  InNPOracleTM a.code (transcript o).code a.accepts (transcript o).accepts

def ClassOf (r : Motion) (c : Cost) (a : Problem) : Prop :=
  match r, c with
  | .translation, .perimeter => OracleNP posSLP a
  | _, _ => Reduces a etr

theorem downward (r : Motion) (c : Cost) {a b : Problem} (h : Reduces a b)
    (hb : ClassOf r c b) : ClassOf r c a := by
  cases r <;> cases c
  · exact h.trans hb
  · exact h.elim fun t => InNPOracleTM.of_reduction t hb
  · exact h.trans hb
  · exact h.trans hb

def Hard (r : Motion) (c : Cost) (b : Problem) :=
  ∀ a, ClassOf r c a → Reduces a b

def Complete (r : Motion) (c : Cost) (b : Problem) :=
  ClassOf r c b ∧ Hard r c b

/-- No bits of the input change when forgetting convexity. -/
theorem forget (r : Motion) (c : Cost) :
    Reduces (problem r c .convex) (problem r c .simple) := by
  let g : Input .convex → Input .simple := fun x => ⟨x.data, fun _ => trivial, x.budget⟩
  let t := Turing.idComputableInPolyTime (@encode .convex)
  exact ⟨⟨g, fun _ => Iff.rfl, ⟨t.toTM2ComputableAux, t.time, fun x => t.outputsFun x⟩⟩⟩

theorem both_families (r : Motion) (c : Cost) :
    (∀ f, Complete r c (problem r c f)) ↔
      Hard r c (problem r c .convex) ∧ ClassOf r c (problem r c .simple) := by
  refine ⟨fun h => ⟨(h .convex).2, (h .simple).1⟩, ?_⟩
  rintro ⟨l, u⟩ (_ | _)
  · exact ⟨downward r c (forget r c) u, l⟩
  · exact ⟨u, fun a ha => (l a ha).trans (forget r c)⟩

def Classification := ∀ r c f, Complete r c (problem r c f)

theorem classification_iff : Classification ↔
    (∀ r c, Hard r c (problem r c .convex)) ∧
    (∀ r c, ClassOf r c (problem r c .simple)) := by
  unfold Classification
  simp_rw [both_families, forall_and]

end Hull
#print axioms Hull.classification_iff
